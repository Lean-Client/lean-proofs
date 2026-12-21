// Offline browser fixture. Only the in-memory bundle can choose Pump.fun
// here. No configuration files, signing, upload, RPC or broadcast.
import assert from "node:assert/strict";
import { build } from "esbuild";
import { readFile } from "node:fs/promises";
import { fileURLToPath } from "node:url";
import { b58encode } from "../src/market.js";
const { chromium } = await import(process.env.PLAYWRIGHT_CORE || "playwright-core");
const root=fileURLToPath(new URL("../",import.meta.url));
const key=n=>b58encode(new Uint8Array(32).fill(n));
const fixture={user:key(1),program:key(2),pool:key(3),buyback:key(6),sale:key(4),receipt:key(5)};
const entry=`
import {launchPage} from "./src/launchpage.js";
import {pumpQuote,pumpAddresses,PUMP_ID,PUMP_SLOT,PUMP_DATA,GLOBAL,CONFIG} from "./src/pump.js";
import {key,TOKEN_2022,SYSTEM} from "./src/market.js";
const {user,program,pool,buyback,sale,receipt}=window.demo;
const now=Math.floor(Date.now()/1000), sol=1000000000n;
const params={virtualTokens:1073000000000000n,realTokens:793100000000000n,supply:1000000000000000n,
  virtualSol:30n*sol,protocolBps:195n,creatorBps:30n,maxGross:91492610144n};
const state=new URLSearchParams(location.search).get("state");
const ready=state==="ready",claim=state==="claim",refund=state==="refund",open=state==="open";
const hard=10n*sol,raised=refund?sol/2n:open?2n*sol:12n*sol;
const end=open?now+100:now-100;
const ledger=new Map();
function account(address,owner,size,lamports=1000000n) {
  const data=new Uint8Array(size);
  ledger.set(String(address),{owner,data,lamports});
  return data;
}
const u64=(d,i,v)=>new DataView(d.buffer).setBigUint64(i,BigInt(v),true);
const loader="BPFLoaderUpgradeab1e11111111111111111111111";
account(pool,loader,36);
account(program,loader,36);
account(buyback,SYSTEM,0);
account(user,SYSTEM,0,20n*sol);
const clock=account("SysvarC1ock11111111111111111111111111111111","Sysvar1111111111111111111111111111111111111",40);
u64(clock,32,now);
const rent=account("SysvarRent111111111111111111111111111111111","Sysvar1111111111111111111111111111111111111",17);
u64(rent,0,2575);
new DataView(rent.buffer).setFloat64(8,1,true);
const code=account(PUMP_DATA,loader,12);
code[0]=3;
u64(code,4,PUMP_SLOT);
const g=account(GLOBAL,PUMP_ID,1104);
u64(g,0,0x7f726cc8b1e8e8a7n);
g[450]=1;
g.set(key(buyback),741);
u64(g,1096,100n);
const config=account(CONFIG,"pfeeUxB6jkeY1Hxd7CsFCAjcbHA9rWtchMGdZ6VojVZ",109);
u64(config,0,0x9b4c7bdbbb92348fn);
config[65]=1;
u64(config,93,95);
window.curve={...params};
const a=pumpAddresses(sale,program);
const d=account(sale,program,744,raised+10000000n);
d.set(new TextEncoder().encode("LLAUNCH1"));
d.set([a.bump,0,6,claim?2:1,6,9],8);
d.set(a.mint.toBytes(),16); d.set(a.vault.toBytes(),48);
d.set(a.auth.toBytes(),80); d.set(key(user),112);
d[601]=a.mintBump;
[params.virtualTokens,params.virtualSol,params.realTokens,params.supply,params.protocolBps,params.creatorBps].forEach((n,i)=>{
  u64(d,608+i*8,n);
  if(i<4)u64(g,73+i*8,n);
});
[["Test <mint>",379],["TST",411],["https://metadata.example.com/token.json",421]].forEach(([v,i],j)=>{
  d[376+j]=v.length;d.set(new TextEncoder().encode(v),i);
});
[now-90000,now-86500,end,end+172800,sol,hard].forEach((v,i)=>u64(d,176+i*8,v));
u64(d,256,raised); u64(d,264,2);
if(claim) {
  const q=pumpQuote(params,hard);
  u64(d,272,q.accepted); u64(d,224,q.tokens); u64(d,280,now-5);
  d.set(a.curve.toBytes(),320);
  const m=account(a.mint,TOKEN_2022,82);
  m[44]=6; m[45]=1; u64(m,36,params.supply);
  const vault=account(a.vault,TOKEN_2022,165);
  vault.set(a.mint.toBytes(),0);vault.set(a.auth.toBytes(),32);
  vault[108]=1;u64(vault,64,q.tokens);
}
const rc=account(receipt,program,80);
u64(rc,0,0x3130545043524c4cn);
rc.set(key(sale),8);rc.set(key(user),40);u64(rc,72,sol/2n);
window.prompts=[];
const arg=ready||open||claim||refund?sale:state==="list"?"":"new";
const block=()=>{throw Error("Unapproved fixture action");};
const page=launchPage({
  $:id=>document.getElementById(id),esc:v=>String(v??"").replaceAll("&","&amp;").replaceAll("<","&lt;").replaceAll(">","&gt;").replaceAll('"',"&quot;"),
  pins:{devnet:{pump:true,amm:{program:pool}}},base:"/presales",route:()=>["launch",arg],user:()=>({toBase58:()=>user}),
  readerOn:()=>async keys=>{
    u64(config,101,window.curve.creatorBps);
    return keys.map(k=>window.failed && k===GLOBAL?null:ledger.get(k)||null);
  },
  rawRpc:async(_, [owner,opt])=>owner===program?[{pubkey:opt.filters[0].dataSize===744?sale:receipt}]:[],verifyOn:()=>[],getJson:async()=>({}),network(){},readNote:()=>"Fixture",
  short:k=>String(k).slice(0,4)+"…"+String(k).slice(-4),date:t=>new Date(t*1000).toLocaleString(),span:t=>Math.ceil(t/3600)+" hours",
  runButton:async(button,fn)=>{
    try { return await fn(); }
    catch(e) { if(button.id!=="lPump" || !e.message.includes("fees changed")) throw e; }
  },confirmTx:async(...args)=>{window.prompts.push(args);return false;},
  go:block,toast:block,send:block,signProject:block,askWallet:block,
});
await page.show(arg,"nav");
document.body.dataset.ready="1";`;
// Expose a devnet-only fixture pin in memory. The production page, sale
// decoder, Pump readers and unsigned builders consume the account bytes above.
const mock={name:"offline",setup(build){
  build.onLoad({filter:/\/pumpBuild\.js$/},()=>({contents:`
    export const pumpBuild=location.search.includes("disabled")?null:
      {program:window.demo.program,size:16,build:"f".repeat(64)};
  `}));
  build.onLoad({filter:/\/(pumpRead|launchverify)\.js$/},async ({path})=>{
    const js=await readFile(path,"utf8");
    const contents=js
      .replace("pin?.cluster!=='mainnet-beta'","pin?.cluster!=='devnet'")
      .replace("cluster==='mainnet-beta' && pumpBuild","cluster==='devnet' && pumpBuild");
    return {contents,loader:"js"};
  });
}};
const opts={absWorkingDir:root,bundle:true,write:false,target:"es2022",logLevel:"silent"};
const js=(await build({...opts,define:{global:"globalThis"},format:"esm",plugins:[mock],stdin:{contents:entry,resolveDir:root}})).outputFiles[0].text;
const css=(await build({...opts,entryPoints:["src/ui.css"],loader:{".svg":"dataurl"}})).outputFiles[0].text;
const browser=await chromium.launch({args:["--disable-dev-shm-usage"]});
try {
  for(const width of [320,1220]) {
    const tab=await browser.newPage({viewport:{width,height:950},serviceWorkers:"block"});
    tab.setDefaultTimeout(3500);
    await tab.addInitScript(d=>{window.demo=d;},fixture);
    const errors=[];
    tab.on("pageerror",e=>errors.push(e.message));
    const origin="https://fixture.example.com";
    await tab.route("**/*",r=>{
      const url=new URL(r.request().url());
      if(url.origin==="https://metadata.example.com" && url.pathname==="/token.json")
        return r.fulfill({json:{image:origin+"/art.png"},headers:{"Access-Control-Allow-Origin":"*"}});
      if(url.origin!==origin)return r.abort();
      if(url.pathname==="/art.png")return r.fulfill({body:Buffer.from("iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAQAAAC1HAwCAAAAC0lEQVR42mNk+A8AAQUBAScY42YAAAAASUVORK5CYII=","base64"),contentType:"image/png"});
      if(url.pathname==="/app.js")return r.fulfill({body:js,contentType:"text/javascript"});
      if(url.pathname==="/style.css")return r.fulfill({body:css,contentType:"text/css"});
      if(url.pathname!=="/presales")return r.abort();
      return r.fulfill({contentType:"text/html",body:'<!doctype html><meta charset="utf-8"><link rel="stylesheet" href="/style.css"><main class="wrap"><section class="view" id="view-launch"><div id="launch"></div></section></main><script type="module" src="/app.js"></script>'});
    });
    const go=async state=>{
      await tab.goto(origin+"/presales?state="+state);
      assert.deepEqual(errors,[]);
      await tab.waitForSelector('body[data-ready="1"]');
    };
    const fit=async label=>{
      assert.deepEqual(errors,[]);
      assert.equal(await tab.evaluate(()=>document.documentElement.scrollWidth),width,label);
    };
    const click=s=>tab.click(s);
    const prompts=()=>tab.evaluate(()=>window.prompts);
    await go("disabled");
    assert.equal(await tab.locator('[data-venue="6"]').count(),0);
    await go("new");
    await click('[data-venue="6"]');
    assert.equal(await tab.locator("#tSup,#tAdv").count(),0);
    await tab.fill("#tName","New token");
    await tab.fill("#tSym","new mint");
    await tab.fill("#prDescription","Offline project");
    assert.equal(await tab.isDisabled("#tGo"),true);
    await tab.fill("#tSym","TST");
    await fit("token");
    await click("#tGo");
    await fit("terms");
    assert.match(await tab.innerText("#wPanel"),/same slot as token creation .1%./);
    assert.match(await tab.innerText("#wSum"),/793,100,000 tokens/);
    await click('[data-opening="instant"]');
    await click('[data-hours="24"]');
    assert.equal(await tab.inputValue("#wHard"),"91.492610144");
    assert.equal(await tab.locator("[data-quote],#wTeam").count(),0);
    await tab.fill("#wHard","91.492610145");
    await tab.waitForSelector("#wCapIssue:not(:empty)");
    assert.match(await tab.innerText("#wCapIssue"),/maximum/);
    await click('[data-step="3"] button');
    await click("#wAck");
    assert.equal(await tab.isDisabled("#wGo"),true);
    await click('[data-fix="1"]');
    await click("#pfMax");
    await tab.evaluate(()=>window.failed=true);
    await click("#pfRefresh");
    assert.match(await tab.innerText(".pf-limit"),/unavailable/);
    await tab.evaluate(()=>window.failed=false);
    await click("#pfRefresh");
    await click('[data-wallet-mode="fixed"]');
    await tab.fill("#wWalletCap","2");
    await click('[data-fill="1"]');
    await click("#wNext");
    await fit("curve");
    assert.equal(await tab.locator("#wTeam,[data-lp],#wHand").count(),0);
    assert.match(await tab.innerText("#wPanel"),/Creator fee/);
    await click("#wNext");
    await fit("review");
    await click("#wAck");
    await tab.evaluate(()=>window.curve.creatorBps+=1n);
    await click("#wGo");
    assert.equal((await prompts()).length,0);
    assert.equal(await tab.isChecked("#wAck"),false);
    await click("#wAck");
    await click("#wGo");
    assert.equal((await prompts())[0][0],"Publish project details");
    await click('[data-step="0"] button');
    await tab.fill("#prDescription","");
    await click("#prLink summary");
    await tab.fill("#tUri","https://metadata.example.com/token.json");
    await click('[data-step="3"] button');
    await click("#wAck");
    await click("#wGo");
    await tab.waitForFunction(()=>window.prompts.length===2);
    assert.equal((await prompts())[1][0],"Announce Pump.fun sale");
    const announcement=Object.fromEntries((await prompts())[1][1]);
    assert.equal(announcement["Pump.fun creator"],fixture.user);
    assert.equal(announcement["Per wallet"],"2 SOL");
    assert.match(announcement.Caps,/91[.]492610144 SOL/);
    assert.match(announcement.Allocation,/stop/);
    assert.match(announcement.Window,/Immediate/);
    await click('[data-step="0"] button');
    await click("[data-pool-route]");
    assert.equal(await tab.locator("#tSup").count(),1);
    await go("list");
    await fit("discovery");
    assert.match(await tab.innerText(".lcard"),/Pump.fun/);
    assert.doesNotMatch(await tab.innerText(".lcard"),/LP |locked|Starting cap/);
    for(const [state,selector,title] of [["open","#lContribute","Contribute"],["ready","#lPump","Settle on Pump.fun"],["claim","[data-claim]","Claim"],["refund","[data-refund]","Refund"]]) {
      await go(state);
      await fit(state);
      assert.match(await tab.innerText("h1"),/Test <mint>/);
      assert.match(await tab.innerText("#lv-liquidity"),/No launch LP/);
      assert.match(await tab.textContent("#lReviewPrompt"),/check_presale.*devnet.*Pump\.fun.*Stop before any transaction/);
      assert(await tab.locator('[data-copy="lReviewPrompt"]').isVisible());
      assert.equal(await tab.locator("#lAlt,#lReclaim,#lTeam,#lFinalize").count(),0);
      if(state==="open") {
        await tab.fill("#lAmount","1");
        assert.match(await tab.innerText("#lOutcomes"),/25% over/);
      }
      if(state==="ready") {
        await tab.evaluate(()=>window.curve.creatorBps+=1n);
        await click(selector);
        await tab.waitForSelector("#lMsg .bad");
        assert.equal((await prompts()).length,0);
        await tab.evaluate(()=>window.curve.creatorBps-=1n);
      }
      if(state==="claim" || state==="refund") {
        await tab.evaluate(()=>window.failed=true);
        if(state==="refund") assert.match(await tab.innerText(".sale-verification"),/No mint created/);
      }
      await click(selector);
      await tab.waitForFunction(()=>window.prompts.length===1);
      const rows=Object.fromEntries((await prompts())[0][1]);
      if (state==="ready") {
        assert.equal(rows["Excess for contributors"],"2 SOL before receipt rounding");
        assert.equal(rows["Lean fee"],"0.5 SOL");
      }
      if(state==="refund")assert.match(rows["You receive"],/^0[.]5 SOL/);
      if(state==="claim")assert.equal(rows["And back"],"0.083333333 SOL");
      assert.ok((await prompts())[0][0].startsWith(title));
    }
    assert.deepEqual(errors,[]);
    await tab.close();
  }
} finally {await browser.close();}
console.log("Pump.fun offline wizard and receipt checks passed");
