// Offline fixtures. Replace only the enrolled checker identity in this test
// process. The verifier still checks the market binary and both signatures.
import {test} from "node:test";
import assert from "node:assert/strict";
import {registerHooks} from "node:module";
import {readFileSync} from "node:fs";
import {addr, keyOf, UPGRADEABLE} from "../../server/test/world.mjs";
import {encodeConfig} from "../../server/test/encode.mjs";
import {sha256, signedBytes} from "../../server/chain.mjs";
import {FIRST} from "../src/firstVault.js";
import * as M from "../src/market.js";

const signer = keyOf("lp receipt checker"), impostor = keyOf("not enrolled");
const target = new URL("../src/vaultRelease.js", import.meta.url);
const hook = registerHooks({load(url, context, next) {
  if (url !== target.href) return next(url, context);
  const source = readFileSync(target, "utf8").replace(/checker: "[1-9A-HJ-NP-Za-km-z]+"/,
    'checker: "' + signer.publicKey + '"');
  return {format:"module", shortCircuit:true, source};
}});
const {ACTIVE_VAULT: release} = await import(target.href).finally(()=>hook.deregister());
const {matchLpReceipt} = await import("../src/lpReceipt.js");
const {proofId} = await import("../src/freeProof.js");
assert.equal(release.checker, signer.publicKey);

const {market, config, checker, cluster, envHash} = release;
const digest = x => sha256(Buffer.from(x)).toString("hex");
const program = addr("pool program"), prover = addr("proof author");
const statementHash = digest("canonical LP statement"), buildHash = digest("deployed bytes");
const archiveHash = digest("solution"), id = proofId(program, statementHash, archiveHash, prover, cluster);
const common = {v:1, cluster, program, statement_hash:statementHash, build_hash:buildHash, env_hash:envHash};
const binary = readFileSync(new URL("../../build/market-instant.so",import.meta.url));
const kernels={leanchecker:"accept",nanoda:"accept",compare:"accept"};
function signed(fields, key=signer) {
  const record = JSON.stringify(fields), hash = digest(record);
  return {record,hash,signature:M.b58encode(key.sign(signedBytes(Buffer.from(hash,"hex"))))};
}
function fixture({pre={},proof={},preSigner,proofSigner}={}) {
  const preflight = signed({...common, kind:"preflight", result:"ok", flags:["NO_SANITY"],tools:{...kernels,lint:"accept",build:"ok"},
    chain_match:"match", x_s_sha256:digest("statement export"), ...pre}, preSigner);
  const status = {preflight, statement_hash:statementHash, build_hash:buildHash, package_sha256:digest("pkg")};
  const binding = {prover, archive_sha256:archiveHash, preflight_hash:preflight.hash};
  const verdict = signed({...common, ...binding, market, config, kind:"proof",tools:kernels, result:"accepted",
    log_sha256:digest("log"), export_sha256:digest("export"), ...proof}, proofSigner);
  const row = {...common, ...binding, id, verdict, state:"accepted", title:"untrusted title"};
  const info = {cluster, program:{cluster, address:program, free_proofs:[row]}};
  const [canonBase,canonBump] = M.canonBase(config,market);
  const [dataAddress] = M.findProgramAddress([M.key(market)],UPGRADEABLE);
  const pointer = Buffer.alloc(36), storage = Buffer.alloc(45+binary.length), clock = Buffer.alloc(40);
  pointer.writeUInt32LE(2); pointer.set(M.key(dataAddress),4);
  storage.writeUInt32LE(3); storage.set(binary,45);
  clock.writeBigInt64LE(BigInt(Math.floor(Date.now()/1000)),32);
  const accounts = [
    {owner:market,data:encodeConfig({canonBase,canonBump,checker,admin:addr("admin"),feeVault:addr("fee"),
      leanMint:FIRST.leanMint,delay:172800,grace:604800})},
    {owner:UPGRADEABLE,executable:true,data:pointer}, {owner:UPGRADEABLE,executable:false,data:storage},
    {owner:"Sysvar1111111111111111111111111111111111111",data:clock}
  ];
  const reads=[], requests=[];
  const read = {finalized:async keys=>{reads.push(keys);return accounts;}};
  const fetcher = async (url,init)=>{
    requests.push({url,init});
    if(url.endsWith("/api/programs/"+program+"?cluster=mainnet-beta"))return Response.json(info);
    if(url.endsWith("/api/statements/"+statementHash))return Response.json(status);
    throw Error("Unexpected URL");
  };
  const run = opts=>matchLpReceipt({fetcher,read,program,statementHash,buildHash,...opts});
  return {row,info,status,accounts,reads,requests,run,dataAddress};
}

test("returns only signed receipt identifiers for the canonical accepted statement",async()=>{
  const f=fixture();
  f.info.program.free_proofs.unshift({...f.row,verdict:{...f.row.verdict,signature:"invalid"}});
  assert.deepEqual(await f.run(),{id,statementHash,buildHash,archiveHash,preflightHash:f.status.preflight.hash});
  assert.deepEqual(f.reads,[[config,market,f.dataAddress,"SysvarC1ock11111111111111111111111111111111"]]);
  assert.equal(f.requests.length,2);
  for(const {url,init} of f.requests) {
    assert.equal(new URL(url).origin,release.api);
    assert.equal(init.credentials,"omit");
    assert.equal(init.redirect,"error");
    assert.equal(init.method??"GET","GET");
  }
});

test("unrelated, pending and model-only rows never trigger a chain or statement lookup",async()=>{
  for(const patch of [{program:prover},{statement_hash:id},{build_hash:null},{build_hash:id},{env_hash:id},
    {state:"building"},{state:"rejected"},{verdict:null,signed:true,title:"LP locked"}]){
    const f=fixture();
    Object.assign(f.row,patch);
    assert.equal(await f.run(),null);
    assert.equal(f.requests.length,1);
    assert.equal(f.reads.length,0);
  }
});

test("rejects bad signatures, cross-network replays, unsupported builds and mismatched receipts",async()=>{
  for(const options of [{preSigner:impostor},{proofSigner:impostor},
    ...[{chain_match:"differs"},{result:"rejected"},{cluster:"devnet"},{program:prover},{build_hash:id},
      {flags:[]},{flags:["NO_SANITY","NO_SANITY"]},{tools:kernels},{flags:["MODEL_LEVEL"]},{flags:["BAD_ELF"]},{flags:["NOT_SBPF_V3:2"]},{flags:["UNMODELLED_SYSCALL:0"]}]
      .map(pre=>({pre})),
    ...[{program:prover},{market:config},{config:market},{cluster:"devnet"},{prover:program},{result:"rejected"},
      {tools:{...kernels,compare:"reject"}},{archive_sha256:id},{preflight_hash:id},{env_hash:id},{statement_hash:id},{build_hash:id}]
      .map(proof=>({proof}))])
    assert.equal(await fixture(options).run(),null);
});

test("rejects stale time, modified market code and unpinned checker",async()=>{
  for(const corrupt of [a=>a[3].data.fill(0),a=>a[2].data[55]^=1,a=>a[0].data.set(M.key(impostor.publicKey),40)]){
    const f=fixture();
    corrupt(f.accounts);
    assert.equal(await f.run(),null);
  }
});

test("rejects unsafe inputs and fails closed on malformed or oversized responses",async()=>{
  const f=fixture();
  for(const opts of [{program:"../address"},{statementHash:"bad"},{buildHash:null},{api:"https://untrusted.invalid"}])
    assert.equal(await f.run(opts),null);
  assert.equal(f.requests.length,0);
  for(const fetcher of [async()=>{throw Error("offline");},async()=>new Response("<html>"),
      async()=>Response.json({...f.info,padding:"x".repeat(1<<20)}),async()=>Response.json({...f.info,cluster:"devnet"})])
    assert.equal(await f.run({fetcher}),null);
  assert.equal(f.reads.length,0);
});
