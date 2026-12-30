// A present-tense NFT custody check. The caller verifies the launch release,
// selects mainnet and supplies all accounts at one finalized bank. This says
// nothing about previous transfers or what the controller can sign tomorrow.
import {Buffer} from "buffer";
import * as M from "./market.js";
import * as L from "./launch.js";
import * as LV from "./launchverify.js";
import {programStatus,verifiedLp} from "./protocolLp.js";

const check = ok => { if(!ok)throw Error("Unconfirmed position custody"); };
const key = (d,i) => M.b58encode(d.subarray(i,i+32));
const u64 = (d,i) => d.readBigUInt64LE(i);
const u128 = (d,i) => u64(d,i)+(u64(d,i+8)<<64n);
const net = L.NETS.mainnet;

function plan(r) {
  const {l,address,program}=r, damm=l.venue===LV.DAMM;
  check(r.cluster==="mainnet-beta" && !r.error && (damm || l.venue===LV.AMM_V2) &&
    l.state===L.FINALIZED && l.key===address && [0,1].includes(l.terms.lpLock));
  const recipient=l.terms.lpDest, pool=l.pool, mint=l.lpKey;
  const controller=l.protocol ? l.lpToProtocol && !l.invalidProtocolDestination && l.protocol.program : l.lpProgram?.program;
  check(M.isKey(controller) && M.isKey(recipient) && !M.onCurve(M.key(recipient)));
  const pd=String(L.programData(controller));
  const token=damm?M.TOKEN_2022:M.TOKEN, ata=M.ataAddress(recipient,mint,token);
  const venue=damm?"damm-v2":"lean-v2";
  let position=l.position;
  if(damm){
    const v=L.dammVenue({net,L:l.raw,nftMint:mint});
    check(String(v.pool)===pool && String(v.nftOut)===ata);
    position=String(v.position);
  }
  const keys=[address,LV.CLOCK,controller,pd,recipient,pool,position,mint,ata,l.mint];
  if(l.customQuote)keys.push(l.quoteVault);
  check([...keys,program].every(k=>M.isKey(k) && k!==M.SYSTEM) && new Set([...keys,program]).size===keys.length+1);
  return {keys,controller,pd,token,venue,position,pool,mint,recipient,ata};
}

export function custodyKeys(r) {
  try { return plan(r).keys; } catch { return []; }
}

function owned(a,owner) {
  check(a?.executable===false && String(a.owner)===owner && a.data instanceof Uint8Array);
  return Buffer.from(a.data);
}

// Reject unrecognized Token-2022 controls, including permanent delegates,
// hooks and transfer fees. A mint close authority can close a zero-supply mint.
function nftExtensions(d,mint) {
  if(d.length===82)return;
  check(d.length>=170 && d.length!==355 && d[165]===1 && !d.subarray(82,165).some(Boolean));
  const seen=new Set();
  for(let i=166;i<d.length;){
    const tag=d.readUInt16LE(i), size=d.readUInt16LE(i+2);
    i+=4;
    check(i+size<=d.length && !seen.has(tag) && (
      tag===3 && size===32 && [M.SYSTEM,net.dammAuth].includes(key(d,i)) ||
      tag===18 && size===64 ||
      tag===19 && size>=80 && key(d,i+32)===mint));
    seen.add(tag);
    i+=size;
  }
}

function nft(p,accounts) {
  const {token,mint,ata,recipient}=p;
  const m=owned(accounts.get(mint),token), a=owned(accounts.get(ata),token);
  check(m[45]===1 && m[44]===0 && u64(m,36)===1n);
  // DAMM controls its NFT mint and assigns freeze rights to the pool PDA.
  // Accept only that pair or fully revoked authorities. Never a custom issuer.
  const auth=m.readUInt32LE(0),freeze=m.readUInt32LE(46);
  check((!auth&&!freeze) || (token===M.TOKEN_2022 && auth===1 && freeze===1 &&
    key(m,4)===net.dammAuth && key(m,50)===p.pool));
  if(token===M.TOKEN_2022){
    nftExtensions(m,mint);
    check(a.length===170 && a[165]===2 && a.readUInt32LE(166)===7); // ImmutableOwner
  }else check(m.length===82 && a.length===165);
  check(a[108]===1 && key(a,0)===mint && key(a,32)===recipient && u64(a,64)===1n &&
    !a.readUInt32LE(72) && !a.readUInt32LE(109) && !u64(a,121) && !a.readUInt32LE(129));
  // Off-curve alone does not rule out SPL multisig signing. Require an
  // explicit missing account or a non-token account controlled by the PDA.
  const holder=accounts.get(recipient);
  check(holder===null || holder?.executable===false && [M.SYSTEM,p.controller].includes(String(holder.owner)));
}

function dammUnits(pool,pos) {
  // Anchor account:Pool and account:Position. The pool PDA binds both
  // mints, and the position PDA binds the NFT. See Program.checkPosition.
  check(pool.length>=200 && pool.toString("hex",0,8)==="f19a6d0411b16dbc" &&
    pos.length>=200 && pos.toString("hex",0,8)==="aabc8fe47a40f7d0");
  // The finalizer supplied the sqrt price and liquidity. Sale amounts
  // alone cannot recover the exact opening position.
  return [u128(pos,152),u128(pos,184),u128(pos,168),null];
}

// Same integer branches as venue4Position.firstLiquidity. Only compare
// independently reproducible opening units, never current token reserves.
function openingUnits(s) {
  if(s.customToken || s.extendedQuote)return null;
  const sqrt=n=>{
    if(n<2n)return n;
    let x=n, y=(n+1n)/2n;
    while(y<x){ x=y; y=(x+n/x)/2n; }
    return x;
  };
  const f=s.terms.ammV2Fees;
  const a=s.tPool+(f?.virtualA??0n), b=L.poolQuote(s)+(f?.virtualB??0n);
  const amount=a*b<(1n<<64n)?sqrt(a*b):sqrt(a)*sqrt(b);
  check(amount>=1000n);
  return amount;
}

function leanUnits(pool,pos,s,program,token) {
  const [authority,bump]=L.authority(s.pool,LV.NATIVE_AMM);
  const quote=L.quoteAccounts(s,net);
  check(pool.length===1024 && pool.toString("latin1",0,8)==="LEANAMM2" &&
    pos.length===320 && pos.toString("latin1",0,8)==="LEANPOS2" &&
    pool[8]===bump && pool[9]===s.decimals && pool[10]===s.quoteDecimals &&
    key(pool,16)===String(s.mint) && key(pool,48)===String(quote.mint) &&
    key(pool,80)===String(L.ata(authority,s.mint,token)) &&
    key(pool,112)===String(L.ata(authority,quote.mint,quote.tokenProgram)) &&
    key(pool,144)===String(authority) && key(pool,392)===String(L.authOf(s,program)));
  const unlocked=u64(pos,72),permanent=u64(pos,80),vesting=u64(pos,88);
  check(u64(pool,384)>0n && permanent<=u64(pool,216) && u64(pool,216)+unlocked+vesting<=u64(pool,208));
  return [unlocked,permanent,vesting,openingUnits(s)];
}

export function inspectCustody(r,accounts) {
  try {
    const p=plan(r), {controller,pd,token,keys,...identity}=p;
    check(keys.every(k=>accounts.has(k)));
    const sale=owned(accounts.get(r.address),r.program);
    const l=LV.decode(sale,r.address), s=l.raw;
    check(l.state===L.FINALIZED && l.venue===r.l.venue && l.mint===r.l.mint && l.pool===p.pool &&
      l.lpKey===p.mint && l.terms.lpDest===p.recipient && l.terms.lpLock===r.l.terms.lpLock &&
      l.position===r.l.position && l.quote===r.l.quote && l.quoteVault===r.l.quoteVault &&
      l.customToken===r.l.customToken && l.tPool===r.l.tPool && l.used===r.l.used && l.poolBps===r.l.poolBps &&
      s.soft>0n && s.used>=s.soft && s.used===(s.raised<s.hard?s.raised:s.hard) &&
      s.tPool>0n && s.poolBps>0n && s.poolBps<=9500n && (s.protocol || s.poolBps===9500n));
    const clock=accounts.get(LV.CLOCK), exe=accounts.get(controller), data=accounts.get(pd);
    if(l.protocol){
      check(l.lpToProtocol && controller===l.protocol.program && r.l.protocol?.hash===l.protocol.hash &&
        programStatus(controller,clock,exe,data).frozen===true && data.data.length>45 &&
        M.hex(M.sha256(data.data.subarray(45)))===l.protocol.hash);
    }else check(!r.l.protocol && verifiedLp(l,r.l.lpProgram,clock,exe,data));
    if(r.l.customQuote){
      l.raw=L.bindQuote(s,accounts.get(l.quoteVault),r.program,
        {allowFrozenFinalized:true,extendedQuote:!!r.l.extendedQuote});
      check(String(l.raw.quoteMint)===String(r.l.raw.quoteMint) &&
        String(l.raw.quoteTokenProgram)===String(r.l.raw.quoteTokenProgram));
    }
    const fresh=plan({...r,l:{...l,lpProgram:r.l.lpProgram,customQuote:r.l.customQuote}});
    check(fresh.position===p.position && fresh.controller===controller);
    const tp=String(accounts.get(l.mint)?.owner);
    check([M.TOKEN,M.TOKEN_2022].includes(tp));
    const base=owned(accounts.get(l.mint),tp);
    check(base.length>=82 && base[45]===1 && base[44]===s.decimals);
    nft(p,accounts);
    const damm=l.venue===LV.DAMM, venue=damm?net.damm:LV.NATIVE_AMM;
    const pool=owned(accounts.get(p.pool),venue), pos=owned(accounts.get(p.position),venue);
    check(key(pos,8)===p.pool && key(pos,40)===p.mint);
    const [unlocked,permanent,vesting,opening]=damm?dammUnits(pool,pos):leanUnits(pool,pos,l.raw,r.program,tp);
    const units=unlocked+permanent+vesting;
    check(units>0n && (l.terms.lpLock===1 || (!unlocked && !vesting)));
    return {...identity,units:String(units),permanent:String(permanent),vesting:String(vesting),unlocked:String(unlocked),
      openingUnits:opening===null?null:String(opening),atLeastOpening:opening===null?null:units>=opening};
  } catch { return null; }
}
