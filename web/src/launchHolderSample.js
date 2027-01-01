// Public evidence only. A ranking suggests addresses, never balances or
// beneficial owners. Re-read those addresses with the sale, mint and Clock.
import {Buffer} from "node:buffer";
import {V2_GENESIS} from "./ammV2.js";
import {inspectCreatorMint} from "./creatorToken.js";
import * as L from "./launch.js";
import * as LV from "./launchverify.js";
import * as M from "./market.js";
import {PUMP,PUMP_ID} from "./pump.js";

const check=x=>{if(!x)throw Error("Holder sample unavailable");};
const key=(d,i)=>M.b58encode(d.subarray(i,i+32));
const valid=s=>typeof s==="string" && s.length<=44 && M.isKey(s) && M.b58encode(M.key(s))===s;
const validSlot=x=>Number.isSafeInteger(x) && x>0;
const sysvar="Sysvar1111111111111111111111111111111111111";
const commitment="finalized";
const empty=status=>({status,largest_owner_bps:null,largest_unclassified_bps:null,
  creator_bps:null,sampled_bps:null,accounts:0,owners:[]});

function bytes(a,owner){
  check(a?.executable===false && a.owner===owner && a.data?.[1]==="base64" &&
    typeof a.data[0]==="string" && a.data[0].length<=100000);
  const b=Buffer.from(a.data[0],"base64");
  check(b.toString("base64")===a.data[0]);
  return b;
}

// Only label a token account at a known venue's vault address, with the
// expected token authority and a program-owned pool bound to this sale.
function poolVault(l,token,account) {
  if(l.state!==L.FINALIZED || !l.pool || !account)return null;
  const net=L.NETS.mainnet, mint=M.key(l.mint), pool=M.key(l.pool);
  const derive=(program,...seeds)=>M.findProgramAddress(seeds,program)[0];
  const vault=(address,owner)=>({address,owner});
  try{
    if(l.venue===LV.AMM_V2 || l.venue===LV.AMM){
      const v2=l.venue===LV.AMM_V2, program=v2?LV.NATIVE_AMM:net.amm;
      const data=bytes(account,program);
      const [owner,bump]=M.findProgramAddress([Buffer.from("auth"),pool],program);
      check(data.length===(v2?1024:256) && data.toString("latin1",0,8)===(v2?"LEANAMM2":"LEANAMM1") &&
        data[8]===bump && key(data,v2?144:176)===owner);
      const offset=key(data,16)===l.mint ? 80 : key(data,48)===l.mint ? 112 : null;
      check(offset && key(data,offset)===M.ataAddress(owner,l.mint,token));
      return vault(key(data,offset),owner);
    }
    if(l.venue===LV.CPMM && bytes(account,net.cpmm).length)
      return vault(derive(net.cpmm,Buffer.from("pool_vault"),pool,mint),net.cpmmAuth);
    if(l.venue===LV.DAMM && bytes(account,net.damm).length)
      return vault(derive(net.damm,Buffer.from("token_vault"),mint,pool),net.dammAuth);
    if(l.venue===LV.DLMM && bytes(account,String(L.DLMM_PROGRAM)).length)
      return vault(derive(String(L.DLMM_PROGRAM),pool,mint),l.pool);
    if(l.venue===PUMP && bytes(account,PUMP_ID).length &&
      derive(PUMP_ID,Buffer.from("bonding-curve"),mint)===l.pool)
      return vault(M.ataAddress(l.pool,l.mint,token),l.pool);
  }catch{/* An unavailable pool association cannot label or exclude an account. */}
  return null;
}

function tokenAccount(account,address,mint,program) {
  const d=bytes(account,program);
  check((d.length===165 || (program===M.TOKEN_2022 && d.length>=166 && d.length!==355 && d[165]===2)) &&
    key(d,0)===mint && [1,2].includes(d[108]) && d.readUInt32LE(72)<=1 &&
    d.readUInt32LE(109)===0 && d.readUInt32LE(129)<=1);
  const amount=d.readBigUInt64LE(64), delegate=d.readUInt32LE(72) ? key(d,76) : null;
  return {address,owner:key(d,32),amount,frozen:d[108]===2,delegate,
    delegated_base_units:delegate ? String(d.readBigUInt64LE(121)) : null};
}

export async function holderSample(snapshot,rpc) {
  try{
    const {slot:reviewSlot,r}=snapshot, {l,address,program}=r;
    if(r.mint?.pending && l.venue===PUMP)return empty("pending");
    const token=r.mint.tokenProgram;
    check(validSlot(reviewSlot) && valid(address) && valid(program) && valid(l.mint) &&
      l.mint!==M.NATIVE_MINT && [M.TOKEN,M.TOKEN_2022].includes(token));
    const [network,ranking]=await Promise.all([
      rpc("getGenesisHash",[]),rpc("getTokenLargestAccounts",[l.mint,{commitment}])]);
    const ranked=ranking.context.slot, items=ranking.value;
    check(network===V2_GENESIS.mainnet && validSlot(ranked) &&
      Array.isArray(items) && items.length>0 && items.length<=20);
    const keys=items.map(x=>x.address);
    const names=[LV.CLOCK,address,l.mint,...keys];
    if(l.pool)names.push(l.pool);
    check(names.every(valid) && new Set(names).size===names.length);
    const minContextSlot=Math.max(reviewSlot,ranked);
    const bank=await rpc("getMultipleAccounts",[names,{encoding:"base64",commitment,minContextSlot}]);
    const slot=bank.context.slot;
    check(validSlot(slot) && slot>=minContextSlot && slot-Math.min(ranked,reviewSlot)<=150 &&
      Array.isArray(bank.value) && bank.value.length===names.length);
    const [clock,sale,mint,...accounts]=bank.value, time=bytes(clock,sysvar);
    check(time.length===40 && time.readBigUInt64LE(0)===BigInt(slot));
    const now=Number(time.readBigInt64LE(32));
    check(Math.abs(Date.now()/1000-now)<=90);
    const current=LV.decode(bytes(sale,program),address);
    check(current && ["launcher","mint","vault","state","venue","pool","bump"].every(k=>current[k]===l[k]));
    const auth=String(L.authOf(current.raw,program));
    check(auth===r.auth);
    const m=bytes(mint,token);
    check(m.length===82 || token===M.TOKEN_2022 && m.length>=166 && m.length!==355 && !m.subarray(82,165).some(Boolean));
    const controls=inspectCreatorMint(m), supply=controls.supply;
    check(supply>0n && controls.decimals===current.decimals);
    const pool=poolVault(current,token,accounts[keys.length]);
    const owners=new Map();
    let total=0n, count=0;
    for(const [i,id] of keys.entries()){
      const {amount,owner,...account}=tokenAccount(accounts[i],id,l.mint,token);
      if(!amount)continue;
      if(!owners.has(owner))owners.set(owner,{owner,amount:0n,roles:new Set(),token_accounts:[]});
      const row=owners.get(owner);
      let role=null;
      if(id===l.vault && owner===auth)role="launch_escrow";
      else if(id===pool?.address && owner===pool.owner)role="pool_vault";
      else if(owner===l.launcher)role="creator";
      if(role)row.roles.add(role);
      row.amount+=amount;
      row.token_accounts.push({...account,amount_base_units:String(amount),role});
      total+=amount;
      count++;
    }
    check(total>0n && total<=supply);
    const rows=[...owners.values()].sort((a,b)=>a.amount>b.amount?-1:a.amount<b.amount?1:a.owner.localeCompare(b.owner));
    const bps=amount=>amount===undefined ? null : Number(amount*10000n/supply);
    return {status:"sample",commitment,ranking_slot:ranked,slot,observed_at:new Date(now*1000).toISOString(),
      mint:l.mint,mint_supply_base_units:String(supply),decimals:controls.decimals,
      accounts:count,sampled_bps:bps(total),sampled_owners:rows.length,largest_owner_bps:bps(rows[0].amount),
      largest_unclassified_bps:bps(rows.find(x=>!x.roles.size)?.amount),creator_bps:bps(owners.get(l.launcher)?.amount),
      transfer_controls:{freeze_authority:controls.freezeAuthority,permanent_delegate:controls.permanentDelegate,
        transfer_hook:controls.transferHook,transfer_fees:!!controls.transferFee},
      owners:rows.slice(0,10).map(({owner,roles,amount,token_accounts})=>({owner,roles:[...roles],
        amount_base_units:String(amount),bps:bps(amount),accounts:token_accounts.length,token_accounts})),
      limits:[
        "Up to 20 ranked token accounts, grouped by owner address. The largest owner can be a vault. Unclassified owners may also be programs or custodians. One person can control many wallets.",
        "Shares use the current mint supply, rounded down to whole basis points. A missing creator share means no positive balance was observed for the launcher in this sample.",
        "Balances do not establish sellable amounts. Freezes, delegates, transfer fees, hooks and other token extensions can affect control and transfers."
      ]};
  }catch{return empty("unknown");}
}
