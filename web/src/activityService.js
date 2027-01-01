import {reviewSnapshot} from "./fairLaunchReview.js";
import {investigate,address} from "./launchActivity.js";
import {holderSample} from "./launchHolderSample.js";
import {pinnedLaunches} from "./launchverify.js";
import {SYSTEM} from "./market.js";

// No public RPC relay. User input is one sale address. All other keys come
// from the pinned deployment or from successful credits to its sale account.
export function activityService({pins,endpoint,request=fetch}){
  const cache=new Map(),started=[];
  let active=0;
  const fail=()=>{throw Error("Launch history unavailable");};
  async function read(presale){
    const signal=AbortSignal.timeout(17500);
    const send=async(uri,opts)=>{
      const res=await request(uri,{...opts,redirect:"error",credentials:"omit",signal});
      if(!res.ok||!res.body)fail();
      let size=0;
      const chunks=[];
      for await(const c of res.body){
        if((size+=c.length)>8388608)fail();
        chunks.push(c);
      }
      const data=JSON.parse(Buffer.concat(chunks).toString("utf8"));
      if(data.error||data.id!==1||data.jsonrpc!=="2.0")fail();
      return {ok:true,json:async()=>data};
    };
    const pin=pinnedLaunches(pins,"mainnet-beta");
    const snap=await reviewSnapshot([endpoint],send,presale,pin);
    if(!snap?.slot)fail();
    const rpc=async(method,params=[])=>{
      if(!["getGenesisHash","getMultipleAccounts","getTokenLargestAccounts","getTransactionsForAddress"].includes(method))fail();
      const r=await send(endpoint,{method:"POST",headers:{"Content-Type":"application/json"},
        body:JSON.stringify({jsonrpc:"2.0",id:1,method,params})});
      return (await r.json()).result;
    };
    return investigate(snap,rpc,holderSample);
  }
  return async presale=>{
    if(!address(presale)||presale===SYSTEM||!endpoint?.startsWith("https://"))fail();
    const t=Date.now();
    for(const [key,entry] of cache)if(t>=entry.until)cache.delete(key);
    const hit=cache.get(presale);
    if(hit)return hit.promise;
    while(started.length&&t-started[0]>=60000)started.shift();
    if(active>=3||started.length>=25)fail();
    active++;started.push(t);
    const promise=read(presale).catch(()=>{cache.delete(presale);return fail();}).finally(()=>active--);
    cache.set(presale,{promise,until:t+60000});
    return promise;
  };
}
