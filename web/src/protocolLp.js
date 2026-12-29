// Directory entries are discovery hints only. Derive the recipient locally and
// check the loader independently. This cannot create a pinned launch handover.
import {b58encode,findProgramAddress,isKey,key,onCurve} from "./market.js";
import {programData,LOADER_UPG,RECLAIMED} from "./launch.js";
import {CLOCK,clockTime} from "./launchverify.js";
import {ACTIVE_VAULT} from "./vaultRelease.js";

export function programStatus(address,clock,program,data) {
  const unknown={frozen:null};
  try {
    const now=clockTime(clock),owner=String(LOADER_UPG);
    if(clock?.owner!=="Sysvar1111111111111111111111111111111111111"||clock.data.length!==40||
      !now||Math.abs(now-Date.now()/1000)>90)return unknown;
    if(program?.owner!==owner||data?.owner!==owner||!program.executable||data.executable||
      program.data.length!==36||data.data.length<45||![0,1].includes(data.data[12]))return unknown;
    const tag=d=>new DataView(d.buffer,d.byteOffset,d.byteLength).getUint32(0,true);
    if(tag(program.data)!==2||tag(data.data)!==3||b58encode(program.data.slice(4))!==String(programData(address)))return unknown;
    return {frozen:data.data[12]===0,authority:data.data[12]?b58encode(data.data.slice(13,45)):null};
  } catch {return unknown;}
}

export function isLpCandidate(l) {
  const dest=l?.terms?.lpDest;
  return l?.terms?.lpLock===1 && !l.protocol && !l.lpToProtocol && l.state!==RECLAIMED &&
    isKey(dest) && !onCurve(key(dest));
}
const pool=new TextEncoder().encode("pool");
function derive(program) {
  const [destination,bump]=findProgramAddress([pool],program);
  return {program,destination,seed:"pool",bump};
}
export function verifiedLp(l,candidate,clock,program,data) {
  if(!isLpCandidate(l)||!candidate||!isKey(candidate.program))return null;
  const p=derive(candidate.program);
  if(p.destination!==l.terms.lpDest||p.destination!==candidate.destination||
    p.seed!==candidate.seed||p.bump!==candidate.bump)return null;
  return programStatus(p.program,clock,program,data).frozen===true?p:null;
}

export function poolResolver(fetcher=fetch) {
  let cached,expires=0,pending;
  async function directory() {
    if(cached && Date.now()<expires)return cached;
    if(pending)return pending;
    pending=(async()=>{
      const origin=globalThis.location?.origin;
      const host=["https://leanclient.app","https://launch.leanclient.app"].includes(origin)?origin:ACTIVE_VAULT.api;
      const res=await fetcher(host+"/api/programs?cluster=mainnet-beta",{
        credentials:"omit",redirect:"error",referrerPolicy:"no-referrer",signal:AbortSignal.timeout(2500)
      });
      if(!res.ok)throw Error("Directory unavailable");
      const body=await res.json(),index=new Map();
      if(body?.cluster!=="mainnet-beta"||!Array.isArray(body.programs))return index;
      for(const entry of body.programs.slice(0,2000)) {
        if(entry?.cluster!=="mainnet-beta"||typeof entry.address!=="string"||entry.address.length>44||!isKey(entry.address))continue;
        const p=derive(entry.address);
        index.set(p.destination,p);
      }
      expires=Date.now()+60000;
      return cached=index;
    })().finally(()=>{pending=null;});
    return pending;
  }
  async function lookup(launches,cluster) {
    const matches=new Map();
    if(cluster!=="mainnet-beta"||!launches.some(isLpCandidate))return matches;
    try {
      const index=await directory();
      for(const l of launches.filter(isLpCandidate)){
        const p=index.get(l.terms.lpDest);
        if(p)matches.set(p.destination,{...p});
      }
    }catch{/* An unavailable Directory gives no attribution. */}
    return matches;
  }
  async function resolve(launches,cluster,read) {
    const matches=new Map();
    if(!read?.programHeader)return matches;
    const candidates=[...(await lookup(launches,cluster)).values()];
    for(let i=0;i<candidates.length;i+=4){
      const batch=candidates.slice(i,i+4);
      let timer;
      try {
        const keys=batch.flatMap(p=>[p.program,String(programData(p.program))]);
        const [clock,...accounts]=await Promise.race([read.programHeader([CLOCK,...keys]),
          new Promise(resolve=>{timer=setTimeout(()=>resolve([]),3500);})]);
        if(!clock)break;
        batch.forEach((p,j)=>{
          const l=launches.find(l=>l.terms.lpDest===p.destination&&isLpCandidate(l));
          const result=verifiedLp(l,p,clock,accounts[2*j],accounts[2*j+1]);
          if(result)matches.set(p.destination,result);
        });
      }catch{/* Keep the unlocked warning on incomplete or conflicting reads. */}
      finally{clearTimeout(timer);}
    }
    return matches;
  }
  return {lookup,resolve};
}
