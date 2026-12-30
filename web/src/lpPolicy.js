// Only finalized, independently decoded state enters the policy. A Directory
// row may suggest where to look. It cannot choose the claim or set a badge.
import * as L from "./launch.js";
import * as LV from "./launchverify.js";
import * as M from "./market.js";
import {programStatus,verifiedLp,poolResolver,isLpCandidate} from "./protocolLp.js";
import {custodyKeys,inspectCustody} from "./lpCustody.js";
import {inspectModelCode} from "./lpProgramCode.js";
import {lpProofHints,matchLpReceipt} from "./lpReceipt.js";
import {lpStatement} from "./lpStatement.js";
import {SponsorError} from "./sponsor.js";

const main="mainnet-beta", pd=k=>String(L.programData(k)), digest=d=>M.hex(M.sha256(d));
const check=(ok,message="Unable to confirm this launch at a finalized mainnet slot.")=>{if(!ok)throw new SponsorError(message);};
const u64=(a,i)=>new DataView(a.buffer,a.byteOffset,a.byteLength).getBigUint64(i,true);
const controller=l=>l.protocol ? l.lpToProtocol&&!l.invalidProtocolDestination&&l.protocol.program : l.lpProgram?.program;
const venue=l=>l.venue===LV.DAMM?L.NETS.mainnet.damm:l.venue===LV.AMM_V2?LV.NATIVE_AMM:null;
export function lpEligible(l){
  return !!(l && venue(l) && l.terms?.lpLock===1 && M.isKey(controller(l)) &&
    [L.ANNOUNCED,L.FINALIZED].includes(l.state) && M.isKey(l.terms.lpDest) && !M.onCurve(M.key(l.terms.lpDest)));
}
export function lpProofLink(l,policy="no-sign"){
  return lpEligible(l) && M.isKey(l.key) ?
    "https://leanclient.app/directory/submit?lp="+l.key+"&program="+controller(l)+"&policy="+(policy==="fees"?"fees":"no-sign"):null;
}
export function lpKeys(r) {
  if(r?.cluster!==main||!lpEligible(r.l))return [];
  const {l,program,address}=r, id=controller(l), v=venue(l);
  const extra=l.state===L.FINALIZED?custodyKeys(r):[];
  if(l.state===L.FINALIZED&&!extra.length)return [];
  return [...new Set([LV.CLOCK,address,program,pd(program),id,pd(id),l.terms.lpDest,v,pd(v),...extra])];
}

async function context({r,pin,bank,read}){
  const keys=lpKeys(r);
  check(keys.length && pin.cluster===main,"Choose a mainnet Lean AMM v2 or Meteora DAMM v2 sale with a recognized protocol LP recipient.");
  const {slot,accounts}=bank || await read.lpBank(keys);
  check(Number.isSafeInteger(slot)&&slot>0&&keys.every(k=>accounts.has(k)));
  const clock=accounts.get(LV.CLOCK), sale=accounts.get(r.address), launch=r.program;
  const now=LV.clockTime(clock), prog=pin.programs.find(p=>p.program===launch);
  check(clock && clock.executable===false && u64(clock.data,0)===BigInt(slot) &&
    prog?.build && sale?.owner===launch && sale.executable===false);
  const l=LV.decode(sale.data,r.address);
  check(l && l.state===r.l.state && l.venue===r.l.venue && l.venue===prog.venue && l.mint===r.l.mint &&
    l.terms.lpLock===1 && l.terms.lpDest===r.l.terms.lpDest && !LV.refundable(l,now) &&
    l.protocol?.program===r.l.protocol?.program && l.protocol?.hash===r.l.protocol?.hash);
  const deployment=(id,frozen)=>{
    const a=accounts.get(id), b=accounts.get(pd(id)), status=programStatus(id,clock,a,b);
    check(a?.executable===true && b?.executable===false && typeof status.frozen==="boolean" &&
      (!frozen||status.frozen) && b.data.length>45,"The launch and LP controller must be frozen and the venue deployment readable.");
    const written=u64(b.data,4);
    check(written>0n && written<BigInt(slot));
    return {bytes:b.data.subarray(45),slot:Number(written),frozen:status.frozen};
  };
  const release=deployment(launch,true).bytes;
  check(Number.isSafeInteger(prog.size)&&prog.size>0&&release.length>=prog.size&&
    !release.subarray(prog.size).some(Boolean)&&digest(release.subarray(0,prog.size))===prog.build,
    "This launch does not match its published executable.");
  const program=controller(r.l), recipient=l.terms.lpDest, binary=deployment(program,true).bytes;
  if(l.protocol)check(l.lpToProtocol && !l.invalidProtocolDestination && program===l.protocol.program && digest(binary)===l.protocol.hash);
  else check(verifiedLp(l,r.l.lpProgram,clock,accounts.get(program),accounts.get(pd(program))));
  const v=venue(l), dex=deployment(v,false);
  const model=inspectModelCode(binary);
  check(model,"This executable is outside the supported sBPF v3 instruction set. General Directory proofs are still available.");
  const position=l.state===L.FINALIZED?inspectCustody(r,accounts):null;
  const holder=accounts.get(recipient);
  // A program-owned signer account could be repurposed as a token multisig.
  const independent=holder===null || (holder?.owner===M.SYSTEM && holder.executable===false && holder.data.length===0);
  return {program,recipient,sale:r.address,launch,mint:l.mint,venue:v,binary,model,slot,now,position,independent,
    venueSlot:dex.slot,venueHash:digest(dex.bytes),venueFrozen:dex.frozen,stage:l.state===L.FINALIZED?"custody":"announced"};
}
export async function prepareLp(options) {
  const ctx=await context(options);
  check(ctx.independent,"The LP authority must be an empty system account or an uninitialized PDA. A separate account owner could change its signing rules.");
  check(ctx.stage==="announced" || ctx.position && ctx.position.atLeastOpening!==false,
    "Current position custody or liquidity could not be confirmed. Check the NFT, delegates and position balances.");
  return lpStatement(ctx,options.policy,true);
}
export async function prepareSaleLp(sale,policy,read,pin,resolver=poolResolver()) {
  check(M.isKey(sale)&&pin?.cluster===main,"Enter the mainnet Fair Launch address.");
  try{
    const r=await LV.readLaunch({read,pin,address:sale});
    r.cluster=main;
    if(isLpCandidate(r.l)){
      const found=await resolver.lookup([r.l],main);
      r.l.lpProgram=found.get(r.l.terms.lpDest);
    }
    return await prepareLp({r,pin,read,policy});
  }catch(e){
    if(e instanceof SponsorError)throw e;
    throw new SponsorError("Could not verify the mainnet launch and controller. Check the sale address and try again.");
  }
}

export async function assessLp(options){
  try {
    const {r,read,fetcher}=options;
    if(r?.cluster!==main||!lpEligible(r.l))return null;
    const hints=await lpProofHints(controller(r.l),fetcher);
    // Only the canonical package can have this title. This *negative*
    // discovery filter avoids downloading large venue binaries for unrelated
    // proofs. Authorization below always requires both signed hashes.
    if(!hints.some(p=>!p.title || p.title.startsWith("Fair Launch LP v1")))return null;
    const ctx=await context(options);
    if(!ctx.independent || ctx.stage==="custody"&&(!ctx.position || ctx.position.atLeastOpening===false))return null;
    for(const policy of ["no-sign","fees"]){
      const {statementHash,buildHash,program}=await lpStatement(ctx,policy);
      if(!hints.some(p=>p.statement_hash===statementHash&&p.build_hash===buildHash))continue;
      const evidence=await matchLpReceipt({fetcher,read,program,statementHash,buildHash});
      if(!evidence||Math.abs(Date.now()/1000-ctx.now)>90)continue;
      const {stage,slot,position,recipient,venue,venueSlot,venueHash,venueFrozen}=ctx;
      return {...evidence,policy,program,recipient,stage,slot,position,venue,venueSlot,venueHash,venueFrozen,
        observedAt:ctx.now,sale:ctx.sale,claim:policy==="fees"?"LP signer requests restricted to direct venue fee claims":"No LP signer requests in the sBPF model"};
    }
  }catch{/* All missing, stale, conflicting or malformed evidence retains the original warning. */}
  return null;
}
