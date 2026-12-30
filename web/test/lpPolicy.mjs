// Synthetic offline bank and signed Directory responses. No program or Lean
// source runs. Only the enrolled checker identity is replaced in this process.
import {test} from "node:test";
import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import {registerHooks} from "node:module";
import {gunzipSync} from "node:zlib";
import {addr,keyOf,setProgram} from "../../server/test/world.mjs";
import {encodeConfig} from "../../server/test/encode.mjs";
import {signedBytes} from "../../server/chain.mjs";
import {FIRST} from "../src/firstVault.js";
import {checkPackage,readTar} from "../src/pkg.js";
import * as M from "../src/market.js";
import {minimal} from "./lpProgramCode.mjs";

const signer=keyOf("LP policy checker"), impostor=keyOf("LP policy impersonator");
const target=new URL("../src/vaultRelease.js",import.meta.url);
const hook=registerHooks({load(url,ctx,next){
  if(url!==target.href)return next(url,ctx);
  const source=readFileSync(target,"utf8").replace(/checker: "[1-9A-HJ-NP-Za-km-z]+"/,
    'checker: "'+signer.publicKey+'"');
  return {shortCircuit:true,format:"module",source};
}});
const {ACTIVE_VAULT:release}=await import(target.href).finally(()=>hook.deregister());
assert.equal(release.checker,signer.publicKey);
const {fixture}=await import("./lpCustody.mjs");
const {lpDisclosure,lpEvidence}=await import("../src/lpDisclosure.js");
const {assessLp,prepareLp,lpKeys}=await import("../src/lpPolicy.js");
const L=await import("../src/launch.js"), LV=await import("../src/launchverify.js");
const {cluster,market,config,checker,envHash}=release;
const digest=x=>M.hex(M.sha256(Buffer.from(x)));
const pd=k=>String(L.programData(k));
const prover=addr("proof author");
const marketSo=readFileSync(new URL("../../build/market-instant.so",import.meta.url));
function deploy(accounts,address,so,slot) {
  const stub=setProgram({accounts},address,{so,slot,pad:0});
  accounts.get(address).data.set(M.key(pd(address)),4);
  accounts.set(pd(address),accounts.get(stub));
  accounts.delete(stub);
}

const kernels={leanchecker:"accept",nanoda:"accept",compare:"accept"};
function signed(fields,key=signer){
  const record=JSON.stringify(fields), hash=digest(record);
  return {record,hash,signature:M.b58encode(key.sign(signedBytes(Buffer.from(hash,"hex"))))};
}
function directory({program,statementHash,buildHash},key=signer){
  const bindings={v:1,cluster,program,statement_hash:statementHash,build_hash:buildHash,env_hash:envHash};
  const preflight=signed({...bindings,kind:"preflight",result:"ok",flags:["NO_SANITY"],tools:{...kernels,lint:"accept",build:"ok"},
    x_s_sha256:digest("statement export"),chain_match:"match"});
  const archive=digest("solution");
  const id=digest(Buffer.concat([M.publicationMessage(cluster,program,statementHash,archive),Buffer.from(prover)]));
  const proof={...bindings,prover,archive_sha256:archive,preflight_hash:preflight.hash};
  const verdict=signed({...proof,kind:"proof",tools:kernels,market,config,result:"accepted",export_sha256:digest("export"),
    log_sha256:digest("log")},key);
  const row={...proof,id,state:"accepted",verdict,title:"Fair Launch LP v1 · No LP signer requests",signed:true};
  const status={statement_hash:statementHash,build_hash:buildHash,package_sha256:digest("package"),preflight};
  const fetcher=async url=>{
    if(url===release.api+"/api/programs/"+program+"?cluster=mainnet-beta")
      return Response.json({cluster,program:{cluster,address:program,free_proofs:[row]}});
    if(url===release.api+"/api/statements/"+statementHash)return Response.json(status);
    throw Error("Unexpected request");
  };
  return {row,fetcher,status};
}

function world({damm=false,pinned=false,announced=false}={}){
  const f=fixture(damm,pinned,{so:minimal,announced});
  const {r,bank:all,recipient}=f;
  const venue=damm?L.NETS.mainnet.damm:LV.NATIVE_AMM;
  const controller=r.l.protocol?.program??r.l.lpProgram.program;
  all.set(recipient,null);
  const launch=Buffer.from("frozen launch release");
  deploy(all,r.program,launch,2);
  deploy(all,venue,Buffer.from("venue release"),3);
  deploy(all,market,marketSo,4);
  const [canonBase,canonBump]=M.canonBase(config,market);
  all.set(config,{owner:market,executable:false,data:encodeConfig({checker,canonBase,canonBump,
    leanMint:FIRST.leanMint,feeVault:addr("fee"),admin:addr("admin"),delay:172800,grace:604800})});
  const pin={cluster,programs:[{program:r.program,venue:r.l.venue,build:digest(launch),size:launch.length}]};
  const keys=lpKeys(r);
  assert.ok(keys.length>0&&keys.length<=32);
  const bank={slot:200,accounts:new Map(keys.map(k=>{
    assert.ok(all.has(k),"missing synthetic account "+k);
    return [k,all.get(k)];
  }))};
  const read={lpBank:async requested=>{assert.deepEqual(requested,keys);return bank;},
    finalized:async requested=>{
      assert.deepEqual(requested,[config,market,pd(market),LV.CLOCK]);
      return requested.map(k=>all.get(k));
    }};
  return {...f,bank,controller,venue,read,pin};
}

test("signed canonical statements distinguish intended control from current NFT custody",async()=>{
  for(const damm of [false,true])for(const pinned of [false,true])for(const policy of ["no-sign","fees"]){
    const initial=world({announced:true,damm,pinned});
    const prepared=await prepareLp({...initial,policy});
    const pkg=await checkPackage(readTar(gunzipSync(await prepared.archive.arrayBuffer())));
    assert.equal(pkg.statementHash,prepared.statementHash);
    assert.equal(pkg.buildHash,digest(minimal));
    assert.equal(pkg.meta.program,initial.controller);
    const {fetcher,row}=directory(prepared);
    const announced=await assessLp({...initial,fetcher,bank:undefined});
    assert.equal(announced?.stage,"announced");
    assert.equal(announced.position,null);
    assert.equal(lpEvidence({...initial.r.l,lpProof:announced}).label,"Proof · Custody pending");
    const settled=world({pinned,damm});
    const result=await assessLp({...settled,fetcher});
    assert.equal(result?.stage,"custody");
    assert.equal(result.position.position,settled.position);
    assert.equal(result.position.ata,settled.ata);
    assert.equal(result.position.mint,settled.mint);
    assert.equal(result.recipient,settled.recipient);
    assert.equal(result.policy,policy);
    assert.equal(result.id,row.id);
    assert.equal(result.program,settled.controller);
    assert.equal(result.statementHash,pkg.statementHash);
    assert.equal(result.buildHash,pkg.buildHash);
    assert.equal(result.slot,settled.bank.slot);
    assert.equal(result.venueSlot,3);
    assert.equal(result.venueFrozen,true);
    const l={...settled.r.l,lpProof:result};
    assert.equal(lpEvidence(l).label,policy==="fees"?"Fee calls only":"No LP signing");
    const html=lpDisclosure(l,String,String);
    assert.ok(html.includes("/proofs/"+result.id) && html.includes("does not lock this LP"));
    assert.equal(lpEvidence({...l,lpProof:announced}),null);
    assert.equal(lpEvidence({...l,lpProof:{...result,observedAt:result.observedAt-100}}),null);
  }
});

test("titles, model proofs, fake signatures and valid receipts for a different PDA or venue fail closed",async()=>{
  const f=world(), prepared=await prepareLp({...f,policy:"no-sign"});
  for(const source of [directory(prepared,impostor),directory({...prepared,statementHash:digest("unrelated model")}),
    directory(await prepareLp({...world({pinned:true}),policy:"no-sign"})),
    directory(await prepareLp({...world({damm:true}),policy:"no-sign"}))]){
    source.row.title="Fair Launch LP v1 · No LP signer requests";
    source.row.verdict.signed=true;
    assert.equal(await assessLp({...f,fetcher:source.fetcher}),null);
  }
  const forged=directory(prepared);
  forged.status.preflight.signature=forged.row.verdict.signature;
  assert.equal(await assessLp({...f,fetcher:forged.fetcher}),null);
});

test("changed code, clocks, authority, position or bank membership invalidate accepted evidence",async()=>{
  const {fetcher}=directory(await prepareLp({...world(),policy:"no-sign"}));
  for(const change of [
    (f,a)=>a.delete(f.recipient),
    (f,a)=>a.set(f.recipient,{owner:M.TOKEN,data:Buffer.alloc(355),executable:false}),
    (f,a)=>a.get(f.ata).data.writeUInt32LE(1,72),
    (f,a)=>a.get(f.position).data.writeBigUInt64LE(1n,72),
    (f,a)=>a.get(f.mint).data.writeUInt32LE(1),
    (f,a)=>a.get(f.r.address).data[644]^=1,
    (f,a)=>a.get(LV.CLOCK).data.fill(0,32),
    f=>f.bank.slot++,
    f=>f.pin.cluster="devnet",
    f=>f.pin.programs[0].build=digest("different build"),
    (f,a)=>a.get(pd(f.r.program)).data[12]=1,
    (f,a)=>a.get(f.pd).data[12]=1,
    (f,a)=>a.get(f.pd).data[45+124]^=1,
    (f,a)=>a.get(pd(f.venue)).data.writeBigUInt64LE(200n,4),
    (f,a)=>a.get(f.pd).data.writeBigUInt64LE(0n,4),
    (f,a)=>a.get(f.venue).executable=false
  ]){
    const f=world();
    change(f,f.bank.accounts);
    assert.equal(await assessLp({...f,fetcher}),null,String(change));
  }
});
