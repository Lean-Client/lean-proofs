// Synthetic public accounts and in-memory responses only. Derive expected
// addresses independently using the Solana SDK.
import test from "node:test";
import assert from "node:assert/strict";
import {PublicKey} from "@solana/web3.js";
import {ANNOUNCED,RECLAIMED,LOADER_UPG} from "../src/launch.js";
import {CLOCK} from "../src/launchverify.js";
import {isLpCandidate,poolResolver,programStatus,verifiedLp} from "../src/protocolLp.js";

const main="mainnet-beta";
const onCurve=new PublicKey(Uint8Array.from([88,...Array(31).fill(102)]));
const clock=(offset=0)=>{
  const data=Buffer.alloc(40);
  data.writeBigInt64LE(BigInt(Math.floor(Date.now()/1000)+offset),32);
  return {owner:"Sysvar1111111111111111111111111111111111111",executable:false,data};
};
function fixture(n=1){
  const id=new PublicKey(new Uint8Array(32).fill(n));
  const [dest,bump]=PublicKey.findProgramAddressSync([Buffer.from("pool")],id);
  const [pd]=PublicKey.findProgramAddressSync([id.toBuffer()],LOADER_UPG);
  const candidate={program:String(id),destination:String(dest),seed:"pool",bump};
  const sale={state:ANNOUNCED,protocol:null,lpToProtocol:false,terms:{lpLock:1,lpDest:String(dest)}};
  const program={owner:String(LOADER_UPG),executable:true,data:Buffer.alloc(36)};
  program.data.writeUInt32LE(2);
  pd.toBuffer().copy(program.data,4);
  const data={owner:String(LOADER_UPG),executable:false,data:Buffer.alloc(45)};
  data.data.writeUInt32LE(3);
  const entry={address:String(id),cluster:main,facts:{frozen:"frozen"}};
  return {candidate,sale,program,data,entry,pd:String(pd)};
}
const body=(...programs)=>({cluster:main,programs});
const resolver=(...entries)=>poolResolver(async()=>Response.json(body(...entries)));
function reader(...fixtures){
  const accounts=new Map(),calls=[];
  for(const f of fixtures){
    accounts.set(f.entry.address,f.program);
    accounts.set(f.pd,f.data);
  }
  return {calls,programHeader:async keys=>{
    calls.push(keys);
    return keys.map(k=>k===CLOCK?clock():accounts.get(k)??null);
  }};
}

test("independent discovery requires the exact pool PDA of the listed program",async()=>{
  const f=fixture(),other=fixture(2);
  const [different]=PublicKey.findProgramAddressSync([Buffer.from("reserve")],new PublicKey(f.entry.address));
  const sales=[f.sale,other.sale,{...f.sale,terms:{lpLock:1,lpDest:String(different)}}];
  const read=reader(f,other);
  const result=await resolver(f.entry).resolve(sales,main,read);
  assert.deepEqual([...result],[[f.sale.terms.lpDest,f.candidate]]);
  assert.deepEqual(read.calls,[[CLOCK,f.entry.address,f.pd]]);
  assert.equal(f.sale.protocol,null);
  assert.equal(f.sale.lpToProtocol,false);
  for(const patch of [{seed:"reserve"},{bump:f.candidate.bump-1},{destination:String(different)},
    {program:other.entry.address},{program:"invalid"}]){
    assert.equal(verifiedLp(f.sale,{...f.candidate,...patch},clock(),f.program,f.data),null);
  }
});

test("ordinary wallets, pinned handovers, locked, burned and reclaimed sales skip discovery",async()=>{
  const f=fixture(),l=f.sale;
  assert(PublicKey.isOnCurve(onCurve.toBytes()));
  assert.equal(isLpCandidate(l),true);
  const excluded=[{...l,protocol:{program:f.entry.address}},{...l,lpToProtocol:true},
    {...l,state:RECLAIMED},...["",String(onCurve),"invalid",null].map(lpDest=>({...l,terms:{lpLock:1,lpDest}})),
    ...[0,2].map(lpLock=>({...l,terms:{...l.terms,lpLock}}))];
  for(const sale of excluded)assert.equal(isLpCandidate(sale),false);
  let fetches=0;
  const service=poolResolver(async()=>{fetches++;return Response.json(body(f.entry))});
  const read=reader(f);
  assert.equal((await service.resolve(excluded,main,read)).size,0);
  assert.equal((await service.resolve([l],"devnet",read)).size,0);
  assert.equal(fetches,0);
  assert.deepEqual(read.calls,[]);
});

test("bad clock, wrong loader or ProgramData, and malformed headers fail closed",()=>{
  const f=fixture(),other=fixture(3);
  const {program,data}=f;
  assert.deepEqual(programStatus(f.entry.address,clock(),program,data),{frozen:true,authority:null});
  const malformed=(account,offset,byte)=>{
    const copy=Buffer.from(account.data);copy[offset]=byte;return {...account,data:copy};
  };
  for(const ck of [null,clock(-100),clock(100),{...clock(),owner:String(onCurve)},{...clock(),data:Buffer.alloc(39)}])
    assert.equal(verifiedLp(f.sale,f.candidate,ck,program,data),null);
  for(const account of [null,other.program,{...program,owner:String(onCurve)},{...program,executable:false},
    {...program,data:program.data.subarray(0,35)},malformed(program,0,3)])
    assert.equal(verifiedLp(f.sale,f.candidate,clock(),account,data),null);
  for(const account of [null,{...data,owner:String(onCurve)},{...data,executable:true},
    {...data,data:data.data.subarray(0,44)},malformed(data,0,2),malformed(data,12,2)])
    assert.equal(verifiedLp(f.sale,f.candidate,clock(),program,account),null);
});

test("cached Directory entries never substitute for fresh immutable deployment evidence",async()=>{
  const f=fixture(),read=reader(f);
  let fetches=0,request;
  const service=poolResolver(async(url,options)=>{
    fetches++;request={url,options};return Response.json(body(f.entry));
  });
  const lookup=()=>service.resolve([f.sale],main,read);
  assert.equal((await lookup()).size,1);
  assert.equal(new URL(request.url).search,"?cluster=mainnet-beta");
  assert.equal(request.options.credentials,"omit");
  assert.equal(request.options.redirect,"error");
  f.data.data[12]=1;
  onCurve.toBuffer().copy(f.data.data,13);
  assert.deepEqual(programStatus(f.entry.address,clock(),f.program,f.data),{frozen:false,authority:String(onCurve)});
  assert.equal((await lookup()).size,0);
  assert.equal(fetches,1);
  assert.equal(read.calls.length,2);
  assert.equal((await service.resolve([f.sale],"devnet",read)).size,0);
  assert.equal(read.calls.length,2);
});

test("missing or cross-cluster Directory evidence never identifies a recipient",async()=>{
  const f=fixture(),read=reader(f);
  for(const fetcher of [
    async()=>{throw Error("offline")},
    async()=>new Response("unavailable",{status:503}),
    async()=>new Response("not JSON"),
    async()=>Response.json({...body(f.entry),cluster:"devnet"}),
    async()=>Response.json({cluster:main,programs:{}}),
    async()=>Response.json(body({...f.entry,cluster:"devnet"},{address:"bad",cluster:main},null)),
  ]){
    assert.equal((await poolResolver(fetcher).resolve([f.sale],main,read)).size,0);
  }
  assert.deepEqual(read.calls,[]);
});

test("unavailable or incomplete finalized reads never trust Directory claims",async()=>{
  const f=fixture(),service=resolver(f.entry);
  for(const read of [undefined,{}, {programHeader:async()=>{throw Error("unavailable")}},
    {programHeader:async()=>[clock(),f.program]}, {programHeader:async()=>[null,f.program,f.data]}]){
    assert.equal((await service.resolve([f.sale],main,read)).size,0);
  }
});

test("batch account reads bind each program to its own destination and deduplicate recipients",async()=>{
  const rows=Array.from({length:5},(_,i)=>fixture(i+1)),read=reader(...rows);
  rows[1].data.data[12]=1;
  const service=resolver(...rows.map(f=>f.entry));
  const sales=[...rows.map(f=>f.sale),rows[0].sale];
  const found=await service.resolve(sales,main,read);
  assert.equal(found.size,4);
  assert.equal(found.has(rows[1].candidate.destination),false);
  for(const i of [0,2,3,4])assert.deepEqual(found.get(rows[i].candidate.destination),rows[i].candidate);
  assert.deepEqual(read.calls.map(keys=>keys.length),[9,3]);
  for(const keys of read.calls)assert.equal(keys[0],CLOCK);
});
