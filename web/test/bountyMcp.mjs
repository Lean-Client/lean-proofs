// Synthetic signed proof records and a local transport. No chain sends, uploads
// to a real checker, account files or execution of any Lean source.
import assert from "node:assert/strict";
import { VersionedTransaction } from "@solana/web3.js";
import { readFileSync } from "node:fs";
import { addr, keyOf } from "../../server/test/world.mjs";
import { encodeBounty, encodeConfig } from "../../server/test/encode.mjs";
import { toyStatement, pkgTar } from "../../server/test/tar.mjs";
import { signedBytes, sha256 } from "../../server/chain.mjs";
import { bountyTools, handleBountyMcp } from "../src/bountyMcp.js";
import handler from "../api/bounty-mcp.js";
import * as M from "../src/market.js";
import { resolve } from "./site.mjs";

const api = "https://example.invalid", node = "https://rpc.example.invalid";
const market = addr("market"), config = addr("config"), mint = addr("mint"), sponsor = addr("sponsor"), payee = keyOf("wallet").publicKey;
const checker = keyOf("checker"), receipt = keyOf("receipt"), base = M.canonBase(config,market);
const origin = "https://proofs.leanclient.app", feeVault = addr("fee");
const hex = b => sha256(Buffer.from(b)).toString("hex");
const sign = (k,bytes,kind = "verdict") => M.b58encode(k.sign(signedBytes(sha256(Buffer.from(bytes)),kind)));
const envHash = hex("test-image"), envName = "lean-4.36.0-kit-0.2.0";
const files = Object.entries(toyStatement()).sort(([a],[b]) => a < b ? -1 : 1)
  .map(([path,text]) => ({path,text,sha256:hex(text),size:Buffer.byteLength(text)}));
const statementHash = hex(files.map(f => f.sha256 + "  " + f.path + "\n").join(""));
const bounty = M.canonicalBounty({market,config,kind:M.SOL,programId:null,buildHash:null,statementHash,envHash}).address;
const cluster = "devnet";
let now = 1815000000, authorized = true, failSim = false, posted = 0, tamper = false, wrongGenesis = false;
const c = {cluster,market_program:market,config,checker:checker.publicKey,receipt_key:receipt.publicKey,
  lean_mint:mint,checking:"allow-list",lean_decimals:6,reveal_window:300,environments:[{name:envName,env_hash:envHash}]};
const preflight = {kind:"preflight",result:"ok",cluster,program:"",env_hash:envHash,statement_hash:statementHash,build_hash:"",flags:["MODEL_LEVEL"]};
const record = JSON.stringify(preflight);
const statement = {statement_hash:statementHash,files,preflight:{record,signature:sign(checker,record)}};
const b = {address:bounty,market,sponsor,canonical:true,state:"open",chain_state:"open",listed:true,expiry:now+5000,submissions:0,
  grace:500,delay:0,reward:"1000000000",kind:"sol",program_id:null,build_hash:null,statement_hash:statementHash,env_hash:envHash,
  statement:{title:"Addition",preflight_result:"ok",subject:"model"},submission_list:[],fee_vault:feeVault};
const closed = {...b,address:addr("closed"),state:"closed",closed:{how:"released"},chain_state:null};
const configData = encodeConfig({admin:addr("admin"),checker:c.checker,feeVault,leanMint:mint,canonBase:base[0],canonBump:base[1],delay:172800,grace:500});
const data = () => encodeBounty({config,sponsor,feeVault,base:BigInt(M.BOUNTY_RENT),expiry:b.expiry,
  grace:b.grace,delay:b.delay,statementHash,envHash,submissions:b.submissions});
const image = (raw,lamports) => ({owner:market,data:[Buffer.from(raw).toString("base64"),"base64"],lamports});
const archive = pkgTar({"Solution.lean":"-- synthetic submission, not compiled\n"});
const sha = hex(archive);
const args = {bounty,prover:payee,archive_sha256:sha}, prep = {...args,statement_hash:statementHash,env_hash:envHash};
const upload = {...args,archive_base64:archive.toString("base64")};
const operation = "prepare_submission", reveal = "reveal_submission";
let submitTx = null;
const fetchFn = async (url,opts = {}) => {
  const ok = o => Response.json(o);
  if (url === node) {
    const {method,params} = JSON.parse(opts.body);
    if (method === "getGenesisHash") return ok({result:wrongGenesis ? "another" : "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG"});
    if (method === "getMultipleAccounts") return ok({result:{value:params[0].map(k => k === config ? image(configData,10000) : k === bounty ? image(data(),M.BOUNTY_RENT+1e9) : null)}});
    if (method === "getLatestBlockhash") return ok({result:{value:{blockhash:addr("block"),lastValidBlockHeight:12345}}});
    if (method === "simulateTransaction") return ok({result:{value:{err:failSim ? {} : null}}});
    if (method === "getTransaction") { assert.equal(params[1].commitment,"finalized"); return ok({result:submitTx}); }
    throw Error("Unknown RPC");
  }
  assert(url.startsWith(api+"/api/"));
  const path = url.slice((api+"/api/").length);
  if (path === "config") return ok(c);
  if (path === "allowed?wallet="+payee) return ok({wallet:payee,allowed:authorized,checking:c.checking});
  if (path === "bounties?state=open") return ok({bounties:[b,closed,...[{listed:false},{superseded:true},{market:addr("old")},{expiry:now},{reward:"0"},{statement:null}].map(p=>({...b,...p}))]});
  if (path === "bounties?state=closed") return ok({bounties:[closed,closed]});
  if (path === "bounties/"+bounty) return ok(b);
  if (path === "bounties/"+closed.address) return ok(closed);
  if (path === "statements/"+statementHash) return ok(statement);
  if (path === "submissions/"+bounty+"/1/archive") {
    assert.equal(opts.method,"POST"); assert.deepEqual(opts.body,archive);
    posted++;
    const r = {v:1,kind:"receipt",bounty,index:1,archive_sha256:sha,uploaded:now};
    return ok({receipt:r,signature:sign(receipt,JSON.stringify(r)+(tamper ? "x" : ""),"receipt"),signer:c.receipt_key});
  }
  throw Error("Unknown API");
};
const options = {api,pins:{devnet:{program:market,config,mint}},verify:{devnet:[node]},verifyMin:{devnet:1},fetchFn,clock:()=>now};
const tools = bountyTools({...options,remote:{api,cluster,market,config,checker:c.checker,receipt:c.receipt_key}});
const pass = async (name,params,t=tools) => {
  const r = await t.call(name,params);
  assert(!r.isError, name+" failed. "+r.content[0].text.slice(0,75));
  assert.deepEqual(JSON.parse(r.content[0].text),JSON.parse(JSON.stringify(r.structuredContent)));
  return r.structuredContent;
};
const blocked = async (name,a,t=tools) => assert((await t.call(name,a)).isError,name+" should be refused");

assert.equal(tools.list().length,8);
assert.equal((await handleBountyMcp(tools,{id:1,method:"initialize"})).result.serverInfo.name,"lean-proofs");
assert.equal(await handleBountyMcp(tools,{method:"notifications/initialized"}),null);
assert.equal((await handleBountyMcp(tools,{id:2,method:"no"})).error.code,-32601);
const archiveOnly = bountyTools(options);
assert.equal((await pass("check_eligibility",{wallet:payee},archiveOnly)).submission_enabled,false);
await blocked(operation,prep,archiveOnly);
await blocked(reveal,upload,archiveOnly);
assert.equal((await pass("list_bounties",{})).available,1);
assert.equal((await pass("list_bounties",{kind:"lean"})).available,0);
assert.equal((await pass("list_practice",{})).examples.length,1);
assert.equal((await pass("get_statement",{bounty:closed.address})).practice_only,true);
await blocked(operation,{...prep,bounty:closed.address});
await blocked("list_bounties",{offset:-1});
await blocked("list_bounties",{limit:26});
await blocked("list_bounties",{rpc:"untrusted"});
await blocked("get_statement",{bounty,file:"../arbitrary"});
await blocked(operation,{...prep,privateKey:"refuse"});
const live = await pass("get_bounty",{bounty,wallet:payee});
assert(live.can_submit && live.accounts_verified && live.statement_verified && live.reward.gross==="1" && live.reward.winner==="0.95" && live.reward.fee==="0.05");
assert.equal((await pass("get_statement",{bounty})).source_untrusted,files[0].text);
assert.equal((await pass("get_statement",{bounty,offset:2})).source_untrusted,files[0].text.slice(2));
authorized=false;
await blocked(operation,prep);
authorized=true;
const verified = statement.preflight;
statement.preflight = {...verified,record:record+" "};
await blocked(operation,prep);
statement.preflight = verified;
files[0].text += " ";
await blocked(operation,prep);
files[0].text = files[0].text.slice(0,-1);
wrongGenesis=true;
await blocked(operation,prep);
wrongGenesis=false;
failSim=true;
await blocked(operation,prep);
failSim=false;
await blocked(operation,{...prep,env_hash:sha});
await blocked(operation,{...prep,statement_hash:sha});
const prepared = await pass(operation,prep);
assert.equal(prepared.commitment,M.hex(M.commitment(bounty,payee,sha)));
assert(!prepared.sent && !prepared.signed);
const v = VersionedTransaction.deserialize(Buffer.from(prepared.transaction_base64,"base64"));
assert(v.signatures.length===1 && v.signatures[0].every(i=>i===0));
const m = v.message, keys = m.staticAccountKeys.map(String), ix = m.compiledInstructions[0];
assert.equal(m.compiledInstructions.length,1);
assert.equal(keys[ix.programIdIndex],market);
assert.deepEqual(ix.accountKeyIndexes.map(i=>keys[i]),[payee,bounty,payee]);
assert.equal(ix.data[0],3);
assert.equal(M.hex(ix.data.slice(1)),prepared.commitment);
assert.equal((await pass("get_submission",args)).found,false);
await blocked(reveal,upload);
const signature = M.b58encode(Buffer.alloc(64,42));
const s = {index:1,commitment:prepared.commitment,prover:payee,payee,sig:signature,slot:42,time:now,reveal_by:now+300,status:"committed"};
b.submissions = 2;
b.submission_list.push(s);
submitTx = {slot:s.slot,blockTime:now,meta:{err:null,logMessages:["Program "+market+" invoke [1]","Program log: 0x4c504d53, 0x1, 0x0, 0x0, 0x0","Program "+market+" success"]},
  transaction:{signatures:[signature],message:{accountKeys:keys,header:m.header,instructions:[{programIdIndex:ix.programIdIndex,accounts:ix.accountKeyIndexes,data:M.b58encode(ix.data)}]}}};
await blocked(operation,prep);
const sub = await pass("get_submission",args);
assert.equal(sub.index,1);
assert(sub.upload.url.endsWith("/1/archive"));
const pending = await pass("get_submission",args,archiveOnly);
assert(!pending.can_reveal && !pending.upload);
s.index=0;
await blocked(reveal,upload);
s.index=1;
submitTx.meta.err = {};
await blocked(reveal,upload);
submitTx.meta.err = null;
await blocked(reveal,{...upload,archive_base64:Buffer.alloc(300).toString("base64")});
authorized=false;
await blocked(reveal,upload);
authorized=true;
now+=300;
await blocked(reveal,upload);
now-=300;
assert.equal(posted,0);
tamper=true;
await blocked(reveal,upload);
tamper=false;
const receiptResult = await pass(reveal,upload);
assert(receiptResult.receipt_verified && receiptResult.receipt.archive_sha256===sha && receiptResult.index===1);
const signedVerdict = JSON.stringify({kind:"check",cluster,market,config,bounty,index:1,statement_hash:statementHash,env_hash:envHash,
  commitment:s.commitment,payee,archive_sha256:sha,result:"accepted"});
b.verdicts=[{index:1,record:signedVerdict,signature:sign(checker,signedVerdict)}];
s.uploaded=now;
s.archive_sha256=sha;
assert.equal((await pass("get_submission",args)).verdict.result,"accepted");
b.verdicts[0].record+=" ";
assert(!(await pass("get_submission",args)).verdict);
assert.equal(posted,2);

const routes = JSON.parse(readFileSync(new URL("../vercel.json",import.meta.url))).rewrites;
const route = host => routes.find(r => r.source === "/mcp" && (r.has||[]).every(x=>x.value===host))?.destination;
assert.equal(route("proofs.leanclient.app"),"/api/bounty-mcp");
assert.equal(route("launch.leanclient.app"),"/api/mcp");
assert(resolve("proofs.leanclient.app","/agents").file.endsWith("/proof-agents.html"));
assert(resolve("launch.leanclient.app","/agents").file.endsWith("/agents.html"));
const http = async (body,headers={},method="POST") => {
  const res={setHeader(){},status(s){this.s=s;return this},json(r){this.body=r},end(){}};
  await handler({method,headers:{"content-type":"application/json",origin,...headers},body},res);
  return res;
};
const msg = {jsonrpc:"2.0",id:1,method:"tools/list"};
assert.equal((await http(msg)).body.result.tools.length,8);
assert.equal((await http(msg,{origin:"https://launch.leanclient.app"})).s,403);
assert.equal((await http(msg,{},"GET")).s,405);
assert.equal((await http(msg,{"content-type":"text/plain"})).s,415);
assert.equal((await http(msg,{"mcp-protocol-version":"bad"})).s,400);
assert.equal((await http({jsonrpc:"2.0",method:"notifications/initialized"})).s,202);
assert.equal((await http("bad")).s,400);
assert.equal((await http({...msg,params:{x:"A".repeat(33000)}})).s,413);
console.log("Bounty MCP passed discovery, signed statements, wallet policy, simulation, exact finalized index, archive receipt, signed verdict, origin and host routes.");
