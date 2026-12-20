import assert from "node:assert/strict";
import * as M from "../src/market.js";
import {DEV,devMarket,devnetDeployment} from "../src/devnet.js";
import {pinnedMarket,checkConfig} from "../src/verify.js";

const pin=pinnedMarket({devnet:devMarket},"devnet",{});
assert.equal(pin.market,DEV.market);
const terms={...pin,kind:M.SOL,programId:DEV.market,buildHash:null,
  statementHash:"6600c57edf5e8d73b16f1daf474a775e62d864848d2880a49b0dc144d005d6f7",
  envHash:DEV.digest.slice(7)};
const bounty="86xktBHQMaTHjsvyLEMibH1vnBeZuPoB9NaEeokDJ5WL";
assert.equal(M.canonicalBounty(terms).address,bounty);
const args={...terms,bounty,sponsor:DEV.mint,canonical:true};
const post=M.post(args);
assert.equal(post.data.length,140);
assert.equal(post.keys.length,4);
assert.throws(()=>M.post({...args,bounty:DEV.config}));
assert.notEqual(M.canonicalBounty({...terms,config:DEV.mint}).address,bounty);
assert.equal(M.post({...args,config:DEV.mint}).keys.length,5);
assert.throws(()=>checkConfig(pin,{owner:DEV.market,data:new Uint8Array(224)}));
const api={cluster:DEV.cluster,market_program:DEV.market,config:DEV.config,checker:DEV.checker,
  lean_mint:DEV.mint,receipt_key:DEV.receipt,checking:"open",devnet:{version:1},delay:60,reveal_window:300,
  refuse_after:600,environments:[{name:DEV.environment,digest:DEV.digest,env_hash:terms.envHash}]};
assert.ok(devnetDeployment(api));
for(const field of Object.keys(api)) assert.ok(!devnetDeployment({...api,[field]:null}),field);
assert.ok(!devnetDeployment({...api,archived:true}));
assert.ok(!devnetDeployment({...api,cluster:"mainnet-beta"}));
console.log("Devnet market pins and deployed v2 format passed");

import {devnetPage,devnetWallet,devnetStatement,marketLink,checkDevnetConfig} from "../src/devnetPage.js";
import {bountyTools} from "../src/bountyMcp.js";
import {gunzipSync} from "node:zlib";
import {checkPackage,readTar,LIMITS} from "../src/pkg.js";
const url=new URL("https://proofs.leanclient.app/devnet/bounties");
assert.ok(devnetPage(url));
for(const wrong of ["https://leanclient.app/devnet/bounties","https://proofs.leanclient.app/bounties?cluster=devnet","https://proofs.leanclient.app/devnetfake"]) assert.ok(!devnetPage(new URL(wrong)));
assert.equal(marketLink("/bounties/post"),"/devnet/bounties/post");
assert.equal(marketLink("/devnet/bounties/post"),"/devnet/bounties/post");
assert.equal(marketLink("/proofs"),"/proofs");
for (const section of ["list","read","assumptions"]) {
  assert.equal(marketLink("/#"+section),"/devnet/directory#"+section);
  assert.equal(marketLink("/devnet/directory#"+section),"/devnet/directory#"+section);
}
assert.throws(()=>devnetWallet({chains:["solana:mainnet"]}));
devnetWallet({chains:["solana:devnet"]});
assert.throws(()=>checkDevnetConfig(api,"posting_enabled"));
const blob=await devnetStatement(DEV.market,"Test statement","Model","def Bounty.Target : Prop := True");
const pkg=await checkPackage(readTar(gunzipSync(await blob.arrayBuffer()),{max:LIMITS.package.unpacked,files:LIMITS.package.files}));
assert.equal(pkg.meta.cluster,"devnet");
assert.equal(pkg.meta.env,DEV.environment);
assert.equal(pkg.meta.program,DEV.market);
await assert.rejects(()=>devnetStatement("invalid","Title","","test"));

const live={...api,devnet:{...api.devnet,submission_enabled:true,posting_enabled:true,reveal_enabled:true}};
const wallet=DEV.mint;
const context={api:DEV.api,pins:{devnet:devMarket},cluster:"devnet",verify:{devnet:[]},devnet:true,
  fetchFn:async url=>Response.json(url.endsWith("/config")?live:{wallet,checking:"open",allowed:true})};
for(const [opt,writable] of [[{},true],[{devnet:false},false],[{api:"https://example.invalid"},false]]) {
  const tools=bountyTools({...context,...opt});
  const response=await tools.call("check_eligibility",{wallet});
  const info=JSON.parse(response.content[0].text);
  assert.equal(info.submission_enabled,writable);
  assert.equal(info.reveal_enabled,writable);
  assert.equal(info.test_funds,true);
}
const proof={program:DEV.market,prover:wallet,statement_hash:terms.statementHash,archive_sha256:"b".repeat(64)};
const {DEV_FREE}=await import("../src/devnet.js");
const {freeMessage,proofId,assertEnabled}=await import("../src/freeProof.js");
const {makePackage}=await import("../src/sponsor.js");
const local=await makePackage(DEV.market,"Claim","Model","def Bounty.Target : Prop := True",DEV_FREE);
const statement=await checkPackage(readTar(gunzipSync(await local.arrayBuffer()),{max:LIMITS.package.unpacked,files:LIMITS.package.files}));
assert.equal(statement.meta.cluster,"devnet");
assert.throws(()=>assertEnabled(DEV_FREE,live));
assert.ok((await bountyTools(context).call("prepare_free_proof",proof)).isError);
Object.assign(live.devnet,{free_version:1,free_enabled:true});
assertEnabled(DEV_FREE,live);
assert.throws(()=>assertEnabled(DEV_FREE,{...live,cluster:"mainnet-beta"}));
const plan=await bountyTools(context).call("plan_program_proof",{program:DEV.market,language:"Lean"});
assert.equal(plan.structuredContent.cluster,"devnet");
assert.equal(plan.structuredContent.submit_url,"https://proofs.leanclient.app/devnet/directory/submit?program="+DEV.market+"&language=Lean");
assert.equal(JSON.parse(plan.structuredContent.statement["bounty.json"]).cluster,"devnet");
const response=await bountyTools(context).call("prepare_free_proof",proof);
const info=response.structuredContent;
assert.equal(info.transaction,false);
assert.equal(info.statement.message,Buffer.from(M.uploadMessage(DEV.cluster,terms.statementHash)).toString());
const params=[DEV.market,terms.statementHash,proof.archive_sha256];
assert.equal(info.solution.message,Buffer.from(freeMessage(...params,DEV.cluster)).toString());
assert.notEqual(info.solution.message,Buffer.from(freeMessage(...params)).toString());
assert.equal(info.solution.proof_id,proofId(...params,wallet,DEV.cluster));
assert.notEqual(info.solution.proof_id,proofId(...params,wallet));
assert.equal(marketLink("/proofs/"+info.solution.proof_id),new URL(info.receipt).pathname);
assert.equal(marketLink("/directory/submit"),"/devnet/directory/submit");
assert.ok((await bountyTools(context).call("get_free_proof",{proof_id:info.solution.proof_id})).isError);
assert.ok(!bountyTools({...context,devnet:false}).list().some(d=>/free_proof/.test(d.name)));
live.checker=DEV.mint;
assert.ok((await bountyTools(context).call("check_eligibility",{wallet})).isError);
console.log("Devnet links, wallet, statement, worker and agent isolation passed");
