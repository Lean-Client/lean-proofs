import assert from "node:assert/strict";
import {readFileSync} from "node:fs";
import handler from "../api/bounty-card.js";
import {ACTIVE_VAULT} from "../src/vaultRelease.js";
import {DEV} from "../src/devnet.js";
import {clientPage} from "../src/clientPage.js";

const address="GsiF1RMnDFHiaLLThf2t594gNpEw9u5xmN9q31M7ShVg";
const base=readFileSync(new URL("../index.html",import.meta.url),"utf8");
assert.equal(clientPage(base,false),readFileSync(new URL("../dist/client-proofs.html",import.meta.url),"utf8"));
let row={address,market:ACTIVE_VAULT.market,state:"open",chain_state:"open",kind:"sol",reward:"100000000",expiry:4102444800,
  statement:{title:'Quota <script>alert(1)</script> & "limits" $& '+ "Z".repeat(600)}};
const urls=[];
globalThis.fetch=async url=>{
  urls.push(url);
  if(!row) throw Error("offline");
  return Response.json(row);
};
const run=async(view,card=address)=>{
  const res={headers:{},setHeader(k,v){this.headers[k]=v},status(n){this.code=n;return this},end(body){this.body=body}};
  await handler({method:"GET",headers:{host:"ignored.example"},query:{view,card}},res);
  return res;
};
for(const bad of ["mine","post","/redirect",["a","b"],"0".repeat(44)])assert.equal((await run("client",bad)).code,404);
assert.equal(urls.length,0);
for(const [view,domain] of [["client","leanclient.app"],["proofs","proofs.leanclient.app"]]){
  const {code,body}=await run(view);
  assert.equal(code,200);
  for(const key of ["twitter:card","twitter:title","twitter:image","twitter:description","og:title","og:url","og:image","og:image:alt","og:description"]) {
    assert.equal(body.split('"'+key+'"').length,2);
  }
  assert.ok(body.includes('content="https://'+domain+'/bounties/'+address+'"'));
  assert.ok(body.includes('name="twitter:card" content="summary_large_image"'));
  assert.ok(body.includes('0.1 SOL · Quota &lt;script&gt;'));
  assert.ok(!body.includes("ignored.example")&&!body.includes("<script>alert(1)")&&!body.includes("Z".repeat(125)));
  assert.equal(body.includes('src="/proof-assets/app.js"'),view==="client");
}
const png=await run("main-image");
assert.equal(png.headers["Content-Type"],"image/png");
assert.equal(png.body.readUInt32BE(16),1200);
assert.equal(png.body.readUInt32BE(20),630);
assert.equal(png.body.toString("hex",0,8),"89504e470d0a1a0a");
row={...row,state:"closed",closed:{how:"released"},statement:{title:"A different claim"}};
assert.match((await run("client")).body,/Mainnet · Paid/);
assert.notDeepEqual((await run("main-image")).body,png.body);
assert.doesNotMatch((await run("devnet")).body,/A different claim/);
row.market=DEV.market;
const dev=await run("devnet");
assert.ok(urls.at(-1).startsWith(DEV.api+"/api/bounties/"));
assert.ok(dev.body.includes("/devnet/bounty-cards/"+address+".png"));
assert.match(dev.body,/Devnet · 0.1 SOL/);
row=null;
const offline=await run("client");
assert.equal(offline.headers["Cache-Control"],"no-store");
assert.match(offline.body,/Solana proof bounty GsiF1R/);
assert.match(offline.body,/proof-assets\/app.js/);
assert.doesNotMatch(offline.body,/Mainnet · Open/);
console.log("Bounty cards passed across hosts, devnet, paid and open vaults, missing data, unsafe titles and PNG responses");
