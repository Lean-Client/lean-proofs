import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import handler from "../api/mcp.js";
import { launchTools } from "../src/mcp.js";
import { readDraft } from "../src/draft.js";

async function post(method, params, extra = {}) {
  const res = { setHeader() {}, status(n) { this.code=n; return this; }, json(v) { this.body=v; }, end() {} };
  await handler({ method:"POST", headers:{"content-type":"application/json"}, body:{jsonrpc:"2.0",id:1,method,params}, ...extra },res);
  return res;
}
assert.equal((await post("initialize")).body.result.serverInfo.name,"lean-launch");
assert.equal((await post("ping",null,{method:"GET"})).code,405);
assert.equal((await post("ping",null,{headers:{origin:"https://invalid.example"}})).code,403);
assert.equal((await post("ping",null,{body:"{"})).code,400);
assert.equal((await post("ping",null,{body:" ".repeat(32769)})).code,413);
assert.equal((await post("",null,{body:{jsonrpc:"2.0",method:"notifications/initialized"}})).code,202);
const list=(await post("tools/list")).body.result.tools;
assert(list.every(t => !t.inputSchema.properties.rpc));
const call=async(name,args={})=>(await post("tools/call",{name,arguments:args})).body.result;
assert((await call("check_programs",{rpc:"https://invalid.example"})).isError);
assert((await call("about",{cluster:"invalid"})).isError);
const {steps}=JSON.parse((await call("replay_proofs")).content[0].text);
assert.match(steps[0].run[0],/checkout --detach 2fe9969b2af6085ac8b7cfc7d5bf7e39bf8f6475$/);
assert.deepEqual(steps[1].run,["make check-built"]);
assert.equal(steps[1].published.length,3);
steps[1].published.forEach((p,i)=>{assert(steps[2].run[i].includes(p.sha256));assert(steps[2].run[i].includes(p.program));});
assert.deepEqual(steps[3].run,["make proofs"]);
const win={};
new Function("window", readFileSync(new URL("../config.js",import.meta.url),"utf8"))(win);
const tools=launchTools({pins:win.LPM.launches,verify:{"mainnet-beta":["https://fixture.invalid"]},
  fetchFn: async()=>new Response(JSON.stringify({result:{value:[null]}}))});
const plan=await tools.call("plan_presale",{token:{name:"Sample",symbol:"SMP",supply:"1000000000"},min_sol:1,max_sol:2,venue:"lean_amm",stop_at_max:true});
assert(!plan.isError);
assert.match(JSON.parse(plan.content[0].text).warnings.join(" "), /rent minimum/);
const link=new URL(JSON.parse(plan.content[0].text).review_and_sign_link);
const parse=h=>readDraft(h,"mainnet-beta");
assert.equal(parse(link.hash).tm.name,"Sample");
assert.equal(parse(link.hash).fill,1);
assert.throws(()=>readDraft(link.hash,"devnet"));
assert.throws(()=>parse("#draft=%"));
const raw=JSON.parse(Buffer.from(link.hash.slice(7),"base64url"));
const changed=patch=>parse("#draft="+Buffer.from(JSON.stringify({...raw,...patch})).toString("base64url"));
assert.equal(changed({ack:true}).ack,undefined);
assert.throws(()=>changed({team:"<script>"}));
assert.throws(()=>changed({venue:99}));
assert.throws(()=>changed({team:"z".repeat(44)}));
const sample={token:{name:"Trader's token",symbol:"T",supply:"1000000000"},min_sol:".5",max_sol:2,venue:"lean_amm"};
const rent=Buffer.alloc(17);
rent.writeBigUInt64LE(2575n);
rent.writeDoubleLE(1,8);
const withRent=launchTools({pins:win.LPM.launches,verify:{"mainnet-beta":["https://fixture.invalid"]},
  fetchFn: async(_url,opts)=>{
    const keys=JSON.parse(opts.body).params[0];
    const value=keys.map(key=>key.startsWith("SysvarRent") ? {owner:"11111111111111111111111111111111",lamports:1,data:[rent.toString("base64"),"base64"]} : null);
    return new Response(JSON.stringify({result:{value}}));
  }});
const caps=async min_sol=>JSON.parse((await withRent.call("plan_presale",{...sample,min_sol})).content[0].text);
assert.deepEqual((await caps("0.02")).warnings,[]);
assert.match((await caps("0.012")).warnings.join(" "), /treasury/);
const half=await tools.call("plan_presale",sample);
assert.equal(parse(new URL(JSON.parse(half.content[0].text).review_and_sign_link).hash).soft,"0.5");
for (const patch of [{min_sol:"1.2.3"},{team_pct:1.234},{token:{...sample.token,decimals:99999}}])
  assert((await tools.call("plan_presale",{...sample,...patch})).isError);
console.log("MCP HTTP, replay and draft checks passed");
