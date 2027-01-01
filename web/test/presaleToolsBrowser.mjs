// Offline. Build in memory, pass static public account fixtures and deny every
// network request. No RPC, wallet extension, external assets or hosted config.
import assert from "node:assert/strict";
import { build } from "esbuild";
import { fileURLToPath } from "node:url";
import { readFile } from "node:fs/promises";
import { encodeV2Fees } from "../src/ammV2Fees.js";
import { addr, newWorld, setProgram, setAccount } from "../../server/test/world.mjs";
import { addLaunch } from "../../server/test/launchworld.mjs";
import {buildLaunchIndex} from "../src/launchIndex.js";
import {pinnedLaunches} from "../src/launchverify.js";
import * as M from "../src/market.js";
import * as L from "../src/launch.js";
import { tokenAccountBytes } from "../../server/test/farmworld.mjs";

const { chromium } = await import(process.env.PLAYWRIGHT_CORE || "playwright-core");
const root = fileURLToPath(new URL("../", import.meta.url));
const now = Math.floor(Date.now()/1000), program = addr("fixture program"), creator = addr("creator"), user = addr("participant");
const world = newWorld(), so = Buffer.from("fixture"), SOL = 10n ** 9n;
setProgram(world, program, {so,pad:4});
const allocationHash=M.hex(M.sha256(Buffer.concat([so,Buffer.alloc(4)])));
setAccount(world,user,{owner:M.SYSTEM,lamports:50n*SOL});
const make = (name,symbol,token,start,state,launcher) => addLaunch(world, {
  name, launcher, program, token:{name:token,symbol,decimals:6},
  receipts:name === "live" ? [{contributor:user,amount:SOL}] : [],
  l:{start,announced:start-100000,end:start+10000,deadline:start+200000,state,soft:5n*SOL,hard:10n*SOL,
    raised:name === "live" ? SOL : 0n,poolBps:9500,venue:1,table:[{kind:1,amount:100000000000n},{kind:2,amount:95000000000n}]}
});
const live = make("live","ALTO","Alto",now-500,1,creator);
const upcoming = make("soon","Alto","New Alto",now+86400,1,addr("another"));
// A hidden sale still participates in the mint comparison and creator history.
const cancelled = make("ended","OTHER","Alto",now-400000,L.RECLAIMED,creator);
// Reverse schedule order in the feed to check that upcoming cards are sorted.
const later = make("later","FRSH","Fresh",now+172800,1,addr("later"));
const ids = [later.launch,live.launch,upcoming.launch,cancelled.launch];
// Only the collection scenario exposes these accounts in discovery. Include
// another wallet's receipt to ensure the panel counts only this user's share.
const ended = (name, finalized) => addLaunch(world, {
  name, program, token:{name,symbol:finalized?"POOL":"BACK",decimals:6},
  receipts:finalized ? [{contributor:user,amount:SOL},{contributor:creator,amount:19n*SOL}] :
    [{contributor:user,amount:2n*SOL}],
  l:{announced:now-200000,start:now-100000,end:now-2000,deadline:now+170800,
    state:finalized?L.FINALIZED:L.ANNOUNCED,soft:5n*SOL,hard:10n*SOL,
    raised:finalized?20n*SOL:2n*SOL,used:finalized?10n*SOL:0n,
    ...(finalized?{opened:now-1000,pool:addr("completed pool")}:{}),
    poolBps:9500,venue:1,table:[{kind:1,amount:100000000000n},{kind:2,amount:95000000000n}]}
});
const completed=ended("Completed",true), missed=ended("Missed",false);
function fixturePin(name) {
  const program=addr(name), code=Buffer.from("fixture "+name);
  setProgram(world,program,{so:code,pad:4});
  return {program,build:M.hex(M.sha256(code)),size:code.length};
}
const scheduled={capped:{}}, legacy={capped:{}};
for (const key of ["amm","cpmm","damm"]) {
  legacy[key]=key==="amm"?{program,build:M.hex(M.sha256(so)),size:so.length}:fixturePin("legacy "+key);
  legacy.capped[key]=fixturePin("legacy capped "+key);
  scheduled[key]=fixturePin("scheduled "+key);
  scheduled.capped[key]=fixturePin("scheduled capped "+key);
}
const net=L.NETS.mainnet, usdc=net.usdc;
// Open these fixtures by address so discovery and creator history stay unchanged.
const router=addr("handover router"), routerData=setProgram(world,router,{so,pad:4});
const registryHash=M.hex(M.sha256(so)); // Solana Verify ignores the allocation's zero padding.
const seed=Buffer.from("mint"), [destination,destBump]=M.findProgramAddress([seed],router);
const handoverSale = (name,settled) => addLaunch(world,{
  name,launcher:creator,program:legacy.damm.program,net,token:{name,symbol:"TEST",decimals:6},
  l:{venue:3,announced:now-200000,start:now-100000,end:settled?now-3600:now+3600,deadline:now+150000,
    soft:25n*SOL,hard:45n*SOL,poolBps:9500,raised:settled?25n*SOL:SOL,
    state:settled?L.FINALIZED:L.ANNOUNCED,
    ...(settled?{opened:now-1200,used:25n*SOL,pool:addr("handover pool"),lpDone:1,lpKey:addr("LP mint")}:{}),
    protocol:{program:router,hash:allocationHash,destination,destBump,seed},lpToProtocol:true,mintMode:1,
    table:[{kind:1,amount:307692307692n},{kind:2,amount:292307692307n},{kind:4,amount:400000000001n}]}
});
const handover=handoverSale("Handover",false), handedOver=handoverSale("Already settled",true);
// A program's pool PDA receives the LP directly. No handover or code hash
// is recorded in the launch. Use the loader's canonical ProgramData address.
const lpProgram=addr("pool controller"), lpData=String(L.programData(lpProgram));
const fixtureData=setProgram(world,lpProgram,{so,pad:4});
world.accounts.get(lpProgram).data.set(M.key(lpData),4);
world.accounts.set(lpData,world.accounts.get(fixtureData));
world.accounts.delete(fixtureData);
const [lpDest]=M.findProgramAddress([Buffer.from("pool")],lpProgram);
const protocolLp=addLaunch(world,{
  name:"pool recipient",launcher:creator,program:legacy.damm.program,net,token:{name:"Pool recipient",symbol:"PLP",decimals:6},
  l:{venue:3,announced:now-200000,start:now-100000,end:now+3600,deadline:now+150000,
    soft:25n*SOL,hard:45n*SOL,poolBps:9500,raised:SOL,state:L.ANNOUNCED,terms:{lpLock:1,lpDest},
    table:[{kind:1,amount:100000000000n},{kind:2,amount:95000000000n}]}
});
const pending=addLaunch(world,{name:"full",launcher:creator,program:scheduled.amm.program,
  usdc,net,token:{name:"Pending",symbol:"PEND",decimals:6},
  receipts:[{contributor:user,amount:10000000n}],
  l:{announced:now-150000,start:now-500,end:now+10000,deadline:now+182800,state:1,
    soft:5000000n,hard:10000000n,raised:10000000n,poolBps:9500,venue:1,terms:{fill:1,lpLock:1,lpDest:creator},
    table:[{kind:1,amount:100000000000n},{kind:2,amount:95000000000n}]}});
const scheduledSale=(name,venue,program,raised,end)=>addLaunch(world,{
  name,launcher:creator,program,usdc,net,token:{name,symbol:name.slice(0,4),decimals:6},
  l:{announced:now-150000,start:now-10000,end,deadline:end+172800,state:1,
    soft:5000000n,hard:10000000n,raised,poolBps:9500,venue,terms:{fill:1},
    table:[{kind:1,amount:100000000000n},{kind:2,amount:95000000000n}]}});
const dlmmPin=fixturePin("Meteora DLMM");
const nativePin=fixturePin("native AMM v2"), nativeCap=fixturePin("capped native AMM v2");
const native=scheduledSale("Native",4,nativePin.program,10000000n,now-1);
const capped=scheduledSale("Limited",3,scheduled.capped.damm.program,1000000n,now+10000);
const capData=Buffer.from(world.accounts.get(capped.launch).data);
capData.writeUInt32LE(2500001,356);
capData.writeUInt32LE(0,372);
world.accounts.get(capped.launch).data=capData;
const ready=scheduledSale("Ready",2,scheduled.cpmm.program,10000000n,now-1);
const almost=scheduledSale("Nearly",1,scheduled.amm.program,9999999n,now+10000);
setAccount(world,M.ataAddress(user,usdc,M.TOKEN),{owner:M.TOKEN,lamports:2039280,
  data:tokenAccountBytes({owner:user,mint:usdc,amount:50000000n})});
const table=L.altAddresses(net), lut=Buffer.alloc(56+table.length*32);
lut.writeUInt32LE(1);
lut.writeBigUInt64LE((1n<<64n)-1n,4);
table.forEach((pk,i)=>lut.set(pk.toBytes(),56+32*i));
setAccount(world,L.ALTS.mainnet,{owner:"AddressLookupTab1e1111111111111111111111111",lamports:3000000,data:lut});
const clock=Buffer.alloc(40);
clock.writeBigUInt64LE(2n,0);
clock.writeBigInt64LE(BigInt(now),32);
setAccount(world,"SysvarC1ock11111111111111111111111111111111",{owner:"Sysvar1111111111111111111111111111111111111",lamports:1,data:clock});
const creatorBuilds = [];
const instantBuilds = {}, quoteBuilds={};
const raise="JUPyiwrYJFskUPiHa7hkeR8VUtAeFoSYbKedZNsDvCN";
const raiseData=Buffer.alloc(82);raiseData[44]=8;raiseData[45]=1;
setAccount(world,raise,{owner:M.TOKEN,lamports:1461600,data:raiseData});
const t22Mint=addr("plain-2022"), taxMint=addr("taxed-2022");
setAccount(world,t22Mint,{owner:M.TOKEN_2022,lamports:1461600,data:raiseData});
const taxed=Buffer.alloc(278);taxed.set(raiseData);taxed[165]=1;taxed[166]=1;taxed[168]=108;
let splitBuild,extendedPin;
taxed.writeBigUInt64LE(1000000000n,268);taxed.writeUInt16LE(150,276);
taxed.writeUInt32LE(1,0);taxed.set(M.key(user),4);
const hook=addr("executable-hook"), hookMint=addr("hook-token");
const hooked=Buffer.alloc(234);hooked.set(raiseData);hooked[165]=1;hooked[166]=14;hooked[168]=64;
hooked.set(M.key(user),170);hooked.set(M.key(hook),202);
setAccount(world,hook,{owner:M.SYSTEM,lamports:100000,executable:true});
setAccount(world,hookMint,{owner:M.TOKEN_2022,lamports:1461600,data:hooked});
setAccount(world,taxMint,{owner:M.TOKEN_2022,lamports:1461600,data:taxed});
if (process.env.LEAN_LAUNCH_CREATOR) {
  const extendedBytes=await readFile(process.env.LEAN_LAUNCH_CREATOR+"/build/lean_launch_extended_quote_creator.so");
  extendedPin={program:fixturePin("extended raise").program,build:M.hex(M.sha256(extendedBytes)),size:extendedBytes.length};
  const splitBytes=await readFile(process.env.LEAN_LAUNCH_CREATOR+"/build/lean_launch_split_creator.so");
  splitBuild={program:fixturePin("split creator").program,build:M.hex(M.sha256(splitBytes)),size:splitBytes.length};
  for (const venue of ["creator","cpmm","damm","dlmm"]) {
    const bytes=await readFile(process.env.LEAN_LAUNCH_CREATOR+"/build/lean_launch_instant_"+venue+".so");
    const {program}=fixturePin("instant "+venue);
    const tokenBytes=await readFile(process.env.LEAN_LAUNCH_CREATOR+"/build/lean_launch_quote_"+venue+".so");
    quoteBuilds[venue==="creator"?"ammV2Fees":venue]={program:fixturePin("quote "+venue).program,build:M.hex(M.sha256(tokenBytes)),size:tokenBytes.length};
    instantBuilds[venue==="creator"?"ammV2Fees":venue]={program,build:M.hex(M.sha256(bytes)),size:bytes.length};
  }
  for (const suffix of ["","_capped"]) {
    const bytes = await readFile(process.env.LEAN_LAUNCH_CREATOR+"/build/lean_launch_creator"+suffix+".so");
    const {program} = fixturePin("custom "+suffix);
    creatorBuilds.push({program,build:M.hex(M.sha256(bytes)),size:bytes.length});
  }
}
const accounts = [...world.accounts].map(([k,v])=>[k,{...v,data:Array.from(v.data),lamports:String(v.lamports)}]);
const pins = {"mainnet-beta":{amm:legacy.amm}};
const browseFeed=await buildLaunchIndex(pinnedLaunches(pins,"mainnet-beta"),ids,
  async keys=>keys.map(k=>world.accounts.get(k)||null));
assert(browseFeed.preview);
const entry = `
import {launchPage} from "./src/launchpage.js";
import {viewOfPath} from "./src/routes.js";
const {accounts,pins,ids,receipts,user}=window.fixture;
const ledger=new Map(accounts.map(([k,v])=>[k,{...v,data:Uint8Array.from(v.data),lamports:BigInt(v.lamports)}]));
const route=()=>viewOfPath(location.pathname,"",true);
const unexpected=()=>{throw Error("Unexpected transaction or outbound request");};
const esc=s=>String(s??"").replaceAll("&","&amp;").replaceAll("<","&lt;").replaceAll(">","&gt;").replaceAll('"',"&quot;");
window.receiptScans=[];
window.scanCount=0;
const feedMode=sessionStorage.getItem("feed");
const delay=feedMode==="hold"?new Promise(r=>window.releaseLive=r):null;
const readLedger=async keys=>{
  if(delay)await delay;
  if(feedMode==="failed")throw Error("RPC unavailable");
  return keys.map(k=>ledger.get(k)||null);
};
readLedger.programHeader=async keys=>(await readLedger(keys)).map((account,i)=>{
  if(!account)return null;
  const data=account.data.slice(0,45);
  // Emulate a fresh finalized bank even on the last viewport.
  if(keys[i]==="SysvarC1ock11111111111111111111111111111111")
    new DataView(data.buffer).setBigInt64(32,BigInt(Math.floor(Date.now()/1000)),true);
  if(keys[i]===window.fixture.lpData){
    if(sessionStorage.getItem("protocolLp")==="mutable")data[12]=1;
    window.lpHeadersRead=true;
  }
  return {...account,data};
});
const page=launchPage({
  $:id=>document.getElementById(id),esc,route,pins,base:window.fixture.base,network(){},verifyOn:()=>[],readNote:()=>"fixture",
  short:k=>String(k).slice(0,4)+"…"+String(k).slice(-4),date:t=>new Date(t*1000).toLocaleString(),
  span:t=>Math.ceil(t/3600)+" hours", getJson:async()=>({}),
  browseIndex:feedMode?async()=>{
    const feed=structuredClone(window.fixture.browseFeed);
    feed.at=Date.now();
    if(feedMode==="stale")feed.at-=120000;
    if(feedMode==="wrong")feed.programs=[];
    if(feedMode==="outage")throw Error("No index");
    if(feedMode==="omitted")feed.addresses=feed.addresses.filter(a=>a!==sessionStorage.getItem("omit"));
    return feed;
  }:null,
  readerOn:()=>readLedger,
  rawRpc:async(name,[owner,opts])=>{
    const launches=opts.filters[0].dataSize===744;
    if (launches)window.scanCount++;
    else window.receiptScans.push(owner);
    if (owner===sessionStorage.getItem("unavailable")) throw Error("offline release");
    return (launches?ids:receipts).filter(id=>ledger.get(id)?.owner===owner).map(pubkey=>({pubkey}));
  },
  user:()=>sessionStorage.getItem("connected")?{toBase58:()=>user}:null,
  askWallet:async()=>{sessionStorage.setItem("connected","1");await page.show(route()[1],"nav");},
  go:unexpected, send:unexpected, signProject:unexpected, confirmTx:unexpected,
  runButton:(button,fn)=>button.id==="lReadAgain"?fn():unexpected(), toast:unexpected,
});
window.refreshFixture=async ({changeCode,revokeMint}={})=>{
  if(changeCode)ledger.get(changeCode).data[45]^=1;
  if(revokeMint)ledger.get(revokeMint).data.fill(0,0,36);
  await page.show(route()[1],true);
};
await page.show(route()[1],"nav");
document.body.dataset.ready="1";`;
const bundle = { absWorkingDir:root, write:false, bundle:true, logLevel:"silent", target:"es2022" };
const js = (await build({...bundle,format:"esm",define:{global:"globalThis"},stdin:{contents:entry,resolveDir:root}})).outputFiles[0].text;
const css = (await build({...bundle,entryPoints:["src/ui.css"], loader:{".svg":"dataurl"}})).outputFiles[0].text;
const browser = await chromium.launch({args:["--disable-dev-shm-usage"]});
try {
  for (const [width,base] of [[320,"/presales"],[375,""],[768,"/presales"],[1024,"/presales"],[1344,"/presales"]]) {
    const tab = await browser.newPage({viewport:{width,height:920}, serviceWorkers:"block", acceptDownloads:true, hasTouch:width===375});
    tab.setDefaultTimeout(4500);
    const errors=[];
    tab.on("pageerror",e=>errors.push(e.message));
    await tab.addInitScript(f=>{
      window.fixture=f;
      if(sessionStorage.getItem("protocolLp"))f.ids.push(f.protocolLp);
      if (sessionStorage.getItem("collectibles")) for (const sale of f.collectibles) {
        f.ids.push(sale.launch);
        f.receipts.push(...sale.receipts);
      }
      if (sessionStorage.getItem("published")) {
        const all=sessionStorage.getItem("published")==="all";
        if(all) f.pins["mainnet-beta"]=f.legacy;
        f.pins["mainnet-beta"].scheduled=all?f.scheduled:{amm:f.scheduled.amm};
        if(all)f.ids.push(f.capped.launch,f.ready.launch,f.almost.launch);
        if (sessionStorage.getItem("native")) {
          f.scheduled.ammV2=f.nativePin;
          f.scheduled.dlmm=f.dlmmPin;
          f.scheduled.capped.ammV2=f.nativeCap;
          f.ids.push(f.native.launch);
          if (sessionStorage.getItem("creator")) {
            [f.scheduled.ammV2Fees,f.scheduled.capped.ammV2Fees]=f.creatorBuilds;
            f.scheduled.split={ammV2Fees:f.splitBuild};
            f.scheduled.instant=f.instantBuilds;f.scheduled.quote=f.quoteBuilds;f.scheduled.extendedQuote={ammV2Fees:f.extendedPin};
          }
        }
        f.ids.push(f.pending.launch);
        f.receipts.push(...f.pending.receipts);
      }
    },{accounts,pins,ids,browseFeed,receipts:live.receipts,collectibles:[completed,missed],protocolLp:protocolLp.launch,lpData,user,base,legacy,scheduled,pending,capped,ready,almost,dlmmPin,nativePin,nativeCap,native,creatorBuilds,splitBuild,instantBuilds,quoteBuilds,extendedPin});
    const origin="https://launch.example.test";
    let fxCalls=0,fxAge=0,verifiedBuild=false;
    const fx={quotes:{
      So11111111111111111111111111111111111111112:{usd:100,decimals:9},
      [usdc]:{usd:0.98,decimals:6}
    }};
    let activityCalls=0;
    const sampleSignature=M.b58encode(new Uint8Array(64).fill(77));
    await tab.route("**/*",row=>{
      const url = new URL(row.request().url());
      if(url.href==="https://vault-api-production-0901df16.up.railway.app/api/programs?cluster=mainnet-beta")
        return row.fulfill({headers:{"Access-Control-Allow-Origin":"*"},json:{
          cluster:"mainnet-beta",programs:[{address:lpProgram,cluster:"mainnet-beta"}]}});
      if(url.href==="https://verify.osec.io/status/"+router)
        return row.fulfill({headers:{"Access-Control-Allow-Origin":"*"},json:verifiedBuild
          ? {is_verified:true,on_chain_hash:registryHash,executable_hash:registryHash,repo_url:"https://github.com/example/repo",
            commit:"0123456789abcdef0123456789abcdef01234567",last_verified_at:"2026-05-16T13:23:28Z",is_frozen:true,is_closed:false}
          : {is_verified:false,on_chain_hash:"",executable_hash:"",repo_url:"",commit:"",last_verified_at:null,is_frozen:false,is_closed:false}});
      if (url.href==="https://leanclient.app/api/market?feed=prices") {
        fxCalls++;
        return row.fulfill({json:{...fx,observed:Date.now()-fxAge},headers:{"Access-Control-Allow-Origin":"*"}});
      }
      if (url.searchParams.get("feed")==="raise" && url.searchParams.get("mint")===raise)
        return row.fulfill({json:{observed:Date.now(),quotes:{[raise]:{usd:1.75,decimals:8}}},headers:{"Access-Control-Allow-Origin":"*"}});
      if (url.origin!==origin) return row.abort();
      if(url.pathname==="/api/launch-activity"){
        activityCalls++;
        assert.equal(url.search,"?presale="+live.launch);
        assert.equal(row.request().method(),"GET");
        if(activityCalls>1)return row.fulfill({status:503,json:{error:"offline"}});
        return row.fulfill({json:{read_only:true,cluster:"mainnet-beta",presale:live.launch,mint:live.mint,launcher:creator,
          program,observed_at:new Date().toISOString(),slot:88,history:{status:"reconciled",wallets:1,
            first_deposit_at:new Date((now-450)*1000).toISOString(),fill_seconds:null,first_5m_bps:10000,
            top_1_bps:10000,top_5_bps:10000,top_10_bps:10000,creator_bps:0,largest:[{wallet:user,bps:10000,first:{signature:sampleSignature}}]},
          links:{wallets_checked:1,wallets_total:1,sources_checked:1,groups:[{source:creator,kind:"creator",recipients:1,wallets:[user],combined_bps:10000,
            transfers:[{from:creator,to:user,signature:sampleSignature,lamports:"10000000",deposit_lamports:"1000000000"}]}]},
          holders:{status:"sample",mint:live.mint,slot:89,accounts:1,largest_owner_bps:10000,
            owners:[{owner:addr("fixture escrow"),roles:["launch_escrow"],bps:10000}]},
          maps:{bubblemaps:"https://v2.bubblemaps.io/map?address="+live.mint+"&chain=solana"}}});
      }
      if(url.pathname==="/fixture.js") return row.fulfill({body:js,contentType:"text/javascript"});
      if(url.pathname==="/fixture.css") return row.fulfill({body:css,contentType:"text/css"});
      return row.fulfill({contentType:"text/html",body:'<!doctype html><meta charset="utf-8"><link href="/fixture.css" rel="stylesheet"><main class="wrap"><section class="view" id="view-launch"><div id="launch"></div></section></main><script type="module" src="/fixture.js"></script>'});
    });
    const go=async path=>{
      await tab.goto(origin+base+path);
      if(width===768 || width===1024) await tab.evaluate(()=>document.documentElement.dataset.theme="night");
      await tab.waitForSelector('body[data-ready="1"]').catch(e=>{if(errors.length)throw Error(errors[0]);throw e;});
    };
    const fit=async label=>{
      assert.equal(await tab.evaluate(()=>document.documentElement.scrollWidth),width,label+" overflows horizontally");
      if(process.env.PRESALE_SHOTS)await tab.screenshot({path:root+"test/presale-"+label+"-"+width+".png"});
    };
    const saleLink = sale => tab.locator(`.lcard[href="${base}/${sale.launch}"]`);
    const phase = key => tab.locator(`[data-stage="${key}"]`);
    const tile = key => tab.locator(`.sale-tile[data-phase="${key}"]`);
    const warningButtons = tab.locator(".sale-tile button[data-sale-warning]");
    const defaultSales = async () => {
      assert.equal(await tab.locator(".lcard").count(),3);
      assert.equal(await saleLink(cancelled).count(),0);
      assert.equal(await tab.locator(".lcard").evaluateAll(cards=>new Set(cards.map(a=>a.href)).size),3);
      assert.equal(await phase("").getAttribute("aria-pressed"),"true");
      assert.equal(await phase("").locator(".phase-total").textContent(),"3");
      assert.equal(await phase("archive").getAttribute("aria-pressed"),"false");
      assert.equal(await phase("archive").locator(".phase-total").textContent(),"1");
      assert.equal(await warningButtons.count(),2,"Two visible launches share a ticker");
    };
    await go("/");
    await defaultSales();
    assert.equal(await tab.innerText(".fair-hero h1"), "Fair Launches");
    assert.match(await tab.innerText(".fair-hero .primary"),/Create a Fair Launch/);
    assert((await tile("open").locator(".lcard").getAttribute("href")).includes(live.launch));
    assert((await tile("notice").first().locator(".lcard").getAttribute("href")).includes(upcoming.launch));
    assert.match(await tile("open").locator(".fl-terms").textContent(), /0\.00005 – 0\.0001 SOL/);
    assert.match(await tile("notice").first().locator(".fl-terms").textContent(), /Proportional split/);
    await tab.waitForFunction(()=>document.querySelector('.sale-tile[data-phase="open"] .fl-fdv')?.textContent==="≈ $975 – $1,950");
    assert.equal(fxCalls,1,"All listing cards share a price request");
    assert.equal(await tab.locator(".lcard .fl-fdv").count(),3,"Cancelled sales have no opening cap");
    assert.match(await tile("open").locator(".lc-sub").innerText(),/27h 46m 40s notice · Pro rata/);
    await fit("list");
    const warning = tile("open").locator("button[data-sale-warning]");
    const info = tile("open").locator("button[data-sale-info]");
    const panelFor = async button => {
      const id = await button.getAttribute("aria-controls");
      assert(id);
      const panel = tab.locator(`[id="${id}"]`);
      assert.equal(await panel.count(),1,"Each disclosure targets one panel");
      return panel;
    };
    const disclosure = async (button, panel, open) => {
      await panel.waitFor({state:open?"visible":"hidden"});
      assert.equal(await button.getAttribute("aria-expanded"),String(open));
      if (open) {
        const box = await panel.boundingBox();
        assert(box.x >= -1 && box.x + box.width <= width + 1,"Panel extends past a screen edge");
        assert(await panel.evaluate(el=>el.scrollWidth<=el.clientWidth+1),"Panel contents overflow");
      }
    };
    const warningPanel = await panelFor(warning), infoPanel = await panelFor(info);
    await disclosure(warning,warningPanel,false);
    await disclosure(info,infoPanel,false);
    assert.equal(await tab.locator(".lcard button").count(),0,"No nested controls inside sale links");
    const board = tab.url();
    if (width===375) {
      await warning.tap();
      await disclosure(warning,warningPanel,true);
      await warning.tap();
      await disclosure(warning,warningPanel,false);
    } else {
      await warning.hover();
      await disclosure(warning,warningPanel,true);
      await tab.mouse.move(1,1);
      await disclosure(warning,warningPanel,false);
    }
    // Navigate by keyboard after the mouse/touch interaction so :focus-visible applies.
    await warning.focus();
    await tab.keyboard.press("Shift+Tab");
    await tab.keyboard.press("Tab");
    assert(await warning.evaluate(el=>el===document.activeElement));
    await disclosure(warning,warningPanel,true);
    await tab.keyboard.press("Enter");
    await disclosure(warning,warningPanel,true);
    assert.match(await warningPanel.innerText(),/ticker/i);
    assert.match(await warningPanel.innerText(),/name/i,"Compare with a cancelled launch even when it is hidden");
    await fit("mint warning");
    await tab.keyboard.press("Escape");
    await disclosure(warning,warningPanel,false);
    assert(await warning.evaluate(el=>el===document.activeElement),"Escape leaves focus on the trigger");
    await info.click();
    await disclosure(info,infoPanel,true);
    assert.match(await infoPanel.innerText(),/Proportional split/);
    await fit("terms");
    await tab.locator("#lFind input").click();
    await disclosure(info,infoPanel,false);
    assert.equal(tab.url(),board,"Reading a warning or terms must not open the sale");
    await tab.fill("#lFind input",cancelled.mint);
    assert.equal(await tab.locator(".lcard").count(),0);
    await tab.click("#lShowArchive");
    assert.equal(await tab.inputValue("#lFind input"),cancelled.mint);
    assert.equal(await phase("archive").getAttribute("aria-pressed"),"true");
    assert(await saleLink(cancelled).isVisible());
    assert.equal(await tile("reclaimed").locator(".fl-fdv").count(),0);
    await tab.fill("#lFind input","");
    const followCancelled=tab.locator(`[data-follow="${cancelled.launch}"]`);
    await followCancelled.click();
    await phase("following").click();
    assert(await saleLink(cancelled).isVisible(),"Following keeps saved sales after cancellation");
    await followCancelled.click();
    await phase("").click();
    await defaultSales();
    const view=mode=>tab.locator('[data-layout="'+mode+'"]');
    await view("list").click();
    assert.equal(await view("list").getAttribute("aria-pressed"),"true");
    assert.equal(await tab.locator("#lResults").getAttribute("data-density"),"list");
    await defaultSales();
    await warning.click();
    await disclosure(warning,warningPanel,true);
    await warning.click();
    await disclosure(warning,warningPanel,false);
    await fit("compact");
    await go("/");
    assert.equal(await view("list").getAttribute("aria-pressed"),"true","Remember the selected layout");
    await view("grid").click();
    assert.equal(await view("grid").getAttribute("aria-pressed"),"true");
    if(width===320 || width===1344){
      // Simulate a slow pair of nodes. Cards appear and remain searchable
      // before either direct reader responds. The index cannot attest code.
      await tab.evaluate(()=>sessionStorage.setItem("feed","hold"));
      await tab.goto(origin+base+"/",{waitUntil:"commit"});
      await tab.waitForSelector("[data-preview-loading]");
      await defaultSales();
      assert.equal(await tab.locator(".lc-foot .good[data-build]").count(),0);
      assert.equal(await tab.evaluate(()=>window.scanCount),0);
      await fit("browse preview");
      await tab.fill("#lFind input",live.mint);
      assert.equal(await tab.locator(".lcard").count(),1);
      await tab.evaluate(()=>window.releaseLive());
      await tab.waitForSelector('body[data-ready="1"]');
      await tab.waitForSelector('.lc-foot .good[data-build]');
      assert.equal(await tab.locator("[data-preview-loading]").count(),0);
      assert.equal(await tab.inputValue("#lFind input"),live.mint);
      assert(await tab.locator("#lFind input").evaluate(el=>el===document.activeElement));
      assert.equal(await tab.evaluate(()=>window.scanCount),0);
      // Replacing a snapshot must keep a pinned warning on that exact sale.
      await tab.goto(origin+base+"/",{waitUntil:"commit"});
      await tab.waitForSelector("[data-preview-loading]");
      await warning.click();
      await disclosure(warning,warningPanel,true);
      await tab.evaluate(()=>window.releaseLive());
      await tab.waitForSelector('body[data-ready="1"]');
      await disclosure(warning,warningPanel,true);
      assert(await warning.evaluate(el=>el===document.activeElement));
      await tab.keyboard.press("Escape");
      await disclosure(warning,warningPanel,false);
      await tab.evaluate(()=>sessionStorage.setItem("feed","failed"));
      await go("/");
      await defaultSales();
      assert.match(await tab.innerText("#lResults"),/Live checks were unavailable/);
      assert.equal(await tab.locator(".lc-foot .good[data-build]").count(),0);
      for(const mode of ["stale","wrong","outage"]){
        await tab.evaluate(key=>sessionStorage.setItem("feed",key),mode);
        await go("/");
        await defaultSales();
        assert.equal(await tab.evaluate(()=>window.scanCount),1);
      }
      await tab.evaluate(()=>sessionStorage.removeItem("feed"));
      await go("/");
    }
    await tab.click('[data-stage="open"]');
    assert.equal(await tab.locator(".lcard").count(),1);
    assert((await tab.locator(".lcard").getAttribute("href")).includes(live.launch));
    await tab.click('[data-stage="notice"]');
    assert.equal(await tab.locator(".lcard").count(),2);
    const firstLink=()=>tab.locator(".lcard").first().getAttribute("href");
    assert((await firstLink()).includes(upcoming.launch));
    await tab.selectOption("#lOrder","new");
    assert((await firstLink()).includes(later.launch),"Newest announcement first");
    await tab.selectOption("#lOrder","schedule");
    assert((await firstLink()).includes(upcoming.launch),"Soonest opening first");
    await tab.fill("#lFind input","Fresh");
    assert.equal(await tab.locator(".lcard").count(),1);
    assert((await tab.locator(".lcard").getAttribute("href")).includes(later.launch));
    await tab.fill("#lFind input","");
    await tab.click('[data-stage=""]');
    await defaultSales();
    await tab.locator('[data-follow="'+upcoming.launch+'"]').click();
    assert.equal(await tab.innerText('[data-stage="following"] .phase-total'),"1");
    await tab.locator('[data-stage="following"]').click();
    assert.equal(await tab.locator(".lcard").count(),1);
    const [download] = await Promise.all([tab.waitForEvent("download"),tab.locator("[data-calendar]").click()]);
    assert(download.suggestedFilename().endsWith(".ics"));
    const event = (await readFile(await download.path(),"utf8")).replaceAll("\r\n ","");
    assert(event.includes(upcoming.launch) && event.includes(upcoming.mint) && event.includes("BEGIN:VALARM"));
    assert(event.includes(base ? "URL:https://leanclient.app/presales/" : "URL:https://launch.leanclient.app/"));
    assert(event.includes("Fair Launch opens"));
    await go("/"+upcoming.launch);
    const reviewPrompt=await tab.textContent("#lReviewPrompt");
    assert(await tab.locator('[data-copy="lReviewPrompt"]').isVisible());
    for(const text of ["review_fair_launch",upcoming.launch,upcoming.mint,"Stop before any transaction"]) assert(reviewPrompt.includes(text));
    assert.match(reviewPrompt,/investigate_launch_activity/);
    assert.match(await tab.innerText(".you .lv-timing"),/27h 46m 40s notice/);
    assert.match(await tab.innerText(".lraised"),/Minimum to launch/);
    await tab.waitForFunction(()=>document.querySelector(".lfacts .fl-fdv")?.textContent==="≈ $975");
    for (const id of ["lPersonal","pricePreview","lvTitle","lDetails"]) {
      await tab.click('[data-fl-jump="'+id+'"]');
      assert.equal(await tab.evaluate(()=>document.activeElement.id),id);
    }
    assert.equal(await tab.locator("[data-follow]").getAttribute("aria-pressed"),"true");
    assert.equal(await tab.locator("[data-lv-topic]").count(),4);
    assert.match(await tab.innerText("#lv-upgrades"),/Fair Launch frozen/);
    assert.match(await tab.innerText("#lv-proofs"),/No source match/);
    await tab.click("#lv-upgrades");
    assert.match(await tab.innerText("#lv-details-upgrades"),/Frozen · build matches/);
    assert.match(await tab.innerText("#lv-details-upgrades"),/Could not confirm/);
    await fit("upgrade evidence");
    await tab.click("#lv-token");
    assert(await tab.locator("#lv-details-upgrades").isHidden());
    const check=tab.locator(".lv-row").filter({hasText:"Mint authority"});
    assert(await check.isVisible());
    assert.equal(await check.locator("a").count(),1);
    assert.match(await check.locator("a").getAttribute("href"),new RegExp(upcoming.mint));
    assert.doesNotMatch(await tab.innerText(".sale-verification"),/Lock recorded|Burn recorded/);
    await fit("verification");
    await tab.click("#lv-proofs");
    assert.match(await tab.innerText("#lv-details-proofs"),/No matching source proof/);
    await tab.click(".lv-agent summary");
    assert(await tab.locator("#lReviewPrompt").isVisible());
    await fit("verification prompt");
    await tab.fill("#lPreviewAmount","2.5");
    assert.match(await tab.innerText("#lOutcomes"),/2\.5 SOL/);
    assert.equal(await tab.inputValue("#lDemandAmount"),"2.5");
    assert.match(await tab.innerText("#lPayout"),/Below the soft cap/);
    await tab.fill("#lDemandAmount","11.000000001");
    assert.match(await tab.innerText("#lPayout"),/Pro rata/);
    await tab.click("#lModelPrice");
    assert.equal(await tab.innerText("#ecRaise"),"11.000000001 SOL");
    assert.equal(await tab.inputValue("#lPreviewAmount"),"2.5");
    assert.equal(await tab.locator("#lAmount").count(),0);
    await go("/"+live.launch);
    await tab.waitForSelector("#lIdentity .mint-caution");
    assert.match(await tab.innerText("#lIdentity"),/different mints/);
    await tab.locator("#lIdentity summary").click();
    assert.equal(await tab.locator("#lIdentity a").count(),2);
    await tab.click("#lConnect");
    await tab.fill("#lAmount","5");
    assert.equal(activityCalls,0,"Opening a sale never starts a wallet investigation");
    await tab.click('[data-fl-jump="lvActivity"]');
    await tab.waitForSelector("#lvActivity .lv-source");
    assert.equal(activityCalls,1);
    assert.match(await tab.innerText("#lvActivity"),/Creator → 1 wallet/);
    assert.match(await tab.textContent("#lvActivity"),/Launch escrow/);
    assert.equal(await tab.locator("#lvActivity a[href*='bubblemaps']").getAttribute("href"),
      "https://v2.bubblemaps.io/map?address="+live.mint+"&chain=solana");
    assert.match(await tab.innerText("#lvActivity"),/cannot establish who controls/);
    const activity=tab.locator("#lvActivity [data-activity-graph]");
    assert.equal(await activity.locator(".node").count(),1);
    await activity.locator(".node").click();
    assert.equal(await activity.locator(".sample a[href*='/tx/']").first().getAttribute("href"),"https://solscan.io/tx/"+sampleSignature);
    assert.equal(await activity.locator(".evidence").evaluate(el=>getComputedStyle(el).backgroundColor),
      await tab.locator("#lvActivity").evaluate(el=>getComputedStyle(el).backgroundColor));
    await activity.locator("summary").click();
    assert.equal(await activity.locator("details").evaluate(el=>el.open),true);
    assert.equal(activityCalls,1,"Inspecting a transfer and the replay is local");
    await tab.click("#lvActivity .lv-funding summary");
    assert.equal(await tab.locator("#lvActivity .lv-funding a[href*='/tx/']").getAttribute("href"),"https://solscan.io/tx/"+sampleSignature);
    assert.match(await tab.innerText("#lvActivity"),/Received 0\.01 SOL/);
    assert.match(await tab.innerText("#lvActivity"),/Deposited 1 SOL/);
    assert.match(await tab.innerText("#lvActivity"),/1 sender against all contributors/);
    await fit("wallet-links");
    await tab.click("#lvActivity > button");
    await tab.getByText("Couldn’t confirm this sale’s activity.",{exact:false}).waitFor();
    assert.equal(await tab.locator("#lvActivity .lv-source").count(),0);
    assert.equal(await activity.count(),0);
    assert.equal(await tab.inputValue("#lAmount"),"5","Investigation failures preserve the contribution form");
    assert.match(await tab.innerText("#lOutcomes"),/6 SOL/);
    assert.match(await tab.innerText("#lOutcomes"),/100,000/);
    await tab.fill("#lAmount","1,5");
    assert.match(await tab.innerText("#lOutcomes"),/decimal point/);
    await tab.fill("#lAmount","5");
    await fit("detail");
    await tab.locator("#lPersonal").scrollIntoViewIfNeeded();
    await fit("calculator");
    assert.equal(await tab.inputValue("#lDemandAmount"),"6");
    await tab.fill("#lDemandAmount","5");
    assert.match(await tab.innerText("#lDemandError"),/at least 6 SOL/);
    assert.equal(await tab.locator("#lPayout").isVisible(),false);
    await tab.press("#lDemand","End");
    assert.equal(await tab.inputValue("#lDemandAmount"),"20");
    assert.match(await tab.innerText("#lPayout"),/30,000 ALTO/);
    assert.match(await tab.innerText("#lPayout"),/3 SOL refundable/);
    await tab.fill("#lPreviewAmount","4");
    assert.equal(await tab.inputValue("#lAmount"),"5","simulator must not edit a transaction");
    assert.match(await tab.innerText("#lCredit"),/Includes 1 SOL/);
    await tab.locator("#lLevels button",{hasText:"25% over"}).click();
    assert.equal(await tab.inputValue("#lDemandAmount"),"12.5");
    assert.match(await tab.innerText("#lPayout"),/40,000 ALTO/);
    assert.match(await tab.innerText("#lPayout"),/1 SOL refundable/);
    await tab.locator(".my-compare summary").click();
    await fit("allocation table");
    const number=tab.locator("#lOutcomes td .my-value").first();
    const split=await number.evaluate(node=>{
      const saved=node.textContent;
      node.textContent="2,564,102.564102";
      const range=document.createRange();
      range.selectNodeContents(node);
      const lines=range.getClientRects().length;
      node.textContent=saved;
      return lines!==1;
    });
    assert.equal(split,false,"the estimate split a number across lines");
    assert((await tab.locator(".sale-tools a").first().getAttribute("href")).startsWith(base+"/creator/"));
    await tab.locator(".sale-tools a").first().click();
    await tab.waitForSelector(".creator-counts");
    assert.equal(await tab.locator(".lcard").count(),2);
    assert(await saleLink(cancelled).isVisible(),"Creator history still includes cancelled launches");
    assert.equal(await tab.locator(".creator-counts b").last().innerText(),"1");
    await fit("creator");
    if (width===375) {
      await tab.evaluate(a=>{sessionStorage.setItem("feed","omitted");sessionStorage.setItem("omit",a);},live.launch);
      await go("/mine");
      assert.equal(await tab.evaluate(()=>window.scanCount),0);
      assert.equal(await tab.locator('.lmyrow[href$="'+live.launch+'"]').count(),1);
      await tab.evaluate(p=>{sessionStorage.removeItem("feed");sessionStorage.setItem("unavailable",p);},program);
      await go("/"+live.launch);
      assert.match(await tab.innerText(".you"),/receipts could not be checked/);
      await tab.evaluate(()=>sessionStorage.removeItem("unavailable"));
      await tab.click("#lReadAgain");
      await tab.waitForSelector(".lmine");
      assert.equal(await tab.locator("#lReadAgain").count(),0);
    }
    if ([320,375,1344].includes(width)) {
      await tab.evaluate(()=>{sessionStorage.setItem("collectibles","1");sessionStorage.removeItem("connected");});
      await go("/");
      const rows=tab.locator("#lCollect .collect-row");
      assert.equal(await rows.count(),0);
      const tokenPage = tab.locator(`.lcard[href="https://leanclient.app/?t=${completed.mint}#token"]`);
      assert(await tokenPage.isVisible());
      assert.match(await tokenPage.innerText(), /10 SOL\s*accepted/, "Settled sales display accepted funds");
      assert.doesNotMatch(await tokenPage.innerText(), /20 SOL/, "Excess is not counted as raised");
      assert.equal(await saleLink(missed).count(),0);
      assert.equal(await saleLink(cancelled).count(),0);
      assert.equal(await phase("archive").locator(".phase-total").textContent(),"2");
      await phase("archive").click();
      assert.equal(await tab.locator(".lcard").count(),2);
      assert(await saleLink(missed).isVisible());
      assert(await saleLink(cancelled).isVisible());
      assert.equal(await tokenPage.count(),0);
      await fit("unfilled");
      await phase("claim").click();
      assert.equal(await tab.locator(".lcard").count(),1);
      assert(await tokenPage.isVisible());
      await phase("").click();
      await tab.click("#lCollectConnect");
      await rows.first().waitFor();
      assert.equal(await rows.count(),2);
      assert.equal(await saleLink(missed).count(),0,"Connecting to claim does not change the discovery filter");
      await fit("claims and refunds");
      for (const [sale,action,expected] of [[completed,"claim",/5,000 POOL \+ 0\.5 SOL/],[missed,"refund",/2 SOL/]]) {
        const path="/"+sale.launch+"?collect=1";
        const row=tab.locator(`#lCollect .collect-row[href="${base}${path}"]`);
        assert.match(await row.innerText(),expected);
        await row.click();
        await tab.waitForSelector(`[data-${action}="${sale.receipts[0]}"]:focus`);
        await go("/");
      }
      await tab.evaluate(()=>sessionStorage.removeItem("collectibles"));
    }
    await go("/new");
    assert.equal(await tab.innerText(".wizard-head h1"),"Create a Fair Launch");
    assert.equal(await tab.locator(".fl-step-meter i").count(),4);
    await tab.fill("#tName","River");
    await tab.fill("#tSym","RVR");
    await tab.click("#wResearch summary");
    const inspectProgram=tab.locator("#wResearchCheck");
    await tab.fill("#wResearchAddress",'<bad address>');
    assert(await inspectProgram.isDisabled());
    assert.equal(await tab.locator("#wResearchLinks a").count(),0);
    await tab.fill("#wResearchAddress",program);
    await inspectProgram.click();
    assert.match(await tab.innerText("#wResearchStatus"),/No upgrade authority/);
    assert((await tab.innerText("#wResearchStatus")).includes(allocationHash));
    const links=await tab.locator("#wResearchLinks a").evaluateAll(rows=>rows.map(a=>[a.pathname+a.search,a.target,a.rel]));
    assert.deepEqual(links.map(([path])=>path),["/p/"+program+"/mainnet-beta","/directory/submit?program="+program,"/bounties/post?program="+program]);
    assert(links.every(([,target,rel])=>target==="_blank" && rel.includes("noopener")));
    await tab.fill("#wResearchAddress",creator);
    assert(!(await tab.innerText("#wResearchStatus")).includes(allocationHash));
    await inspectProgram.click();
    assert.match(await tab.innerText("#wResearchStatus"),/Could not verify/);
    await tab.fill("#wResearchAddress",program);
    await fit("research");
    await tab.click('[data-step="1"] button');
    assert.equal(await tab.inputValue("#wSoft"),"");
    assert.equal(await tab.locator("#ecSoft").count(),0,"sample caps must be explicitly selected");
    await tab.click("#wSample");
    assert.equal(await tab.inputValue("#wHard"),"250");
    await tab.click('[data-adjust="hard-1"]');
    assert.equal(await tab.inputValue("#wHard"),"249");
    await tab.fill("#wSoft","5");
    await tab.fill("#wHard","20");
    await tab.waitForFunction(()=>document.getElementById("ecRaise")?.textContent==="5 SOL");
    assert.equal(await tab.inputValue("#wResearchAddress"),program);
    assert.match(await tab.innerText("#ecValues"),/Implied market cap/);
    const softCap=await tab.locator("#ecValues strong").nth(3).innerText();
    assert.equal(softCap,"≈ $975");
    assert.equal(await tab.innerText("#wSum .fl-fdv"),"≈ $975 – $3,900");
    assert.equal(await tab.innerText('.ec-cap[data-ec-choose="hard"] .fl-fdv'),"≈ $3,900");
    await tab.click('.ec-cap[data-ec-choose="hard"]');
    assert.notEqual(await tab.locator("#ecValues strong").nth(3).innerText(),softCap);
    if (width === 375) {
      // A chart selection never edits a draft until explicitly applied.
      await tab.fill("#ecRange","300");
      assert.equal(await tab.inputValue("#wSoft"),"5");
      await tab.click("#ecSoft");
      assert.equal(await tab.inputValue("#wSoft"),"7.5");
      await tab.click("#ecHard");
      assert.equal(await tab.inputValue("#wHard"),"7.5");
      assert.equal(await tab.innerText("#wCapIssue"),"");
      await tab.fill("#wSoft","7.500000001");
      await tab.waitForFunction(()=>document.getElementById("wCapIssue").innerText.includes("exceed"));
      await tab.click('[data-adjust="soft-1"]');
      assert.equal(await tab.inputValue("#wSoft"),"6.500000001");
      await tab.fill("#wSoft","5");
      await tab.fill("#wHard","20");
    }
    await tab.click('[data-quote="1"]');
    assert.equal(await tab.inputValue("#wSoft"),"");
    assert.equal(await tab.inputValue("#wHard"),"");
    assert.match(await tab.innerText(".w-preview-only"),/USDC/);
    await tab.fill("#wSoft","100.000001");
    await tab.fill("#wHard","500");
    await tab.fill("#wWalletCap","1");
    await tab.click('[data-fill="1"]');
    assert.match(await tab.innerText("#ecStatus"),/scheduled close/);
    assert.match(await tab.innerText("#pricePreview"),/100\.000001 USDC/);
    assert.match(await tab.innerText("#pricePreview"),/1 USDC/);
    assert.equal(await tab.innerText('.ec-cap[data-ec-choose="hard"] .fl-fdv'),"≈ $955.50");
    await fit("usdc");
    await tab.click('[data-quote="0"]');
    assert.equal(await tab.inputValue("#wSoft"),"5");
    assert.equal(await tab.inputValue("#wHard"),"20");
    assert.equal(await tab.inputValue("#wWalletCap"),"");
    assert.match(await tab.innerText(".w-preview-only"),/scheduled/);
    await tab.click('[data-step="0"] button');
    assert(await tab.locator("#tGo").isDisabled());
    await tab.click("#wPriceJump");
    await tab.click('[data-quote="1"]');
    assert.equal(await tab.inputValue("#wSoft"),"100.000001");
    assert.equal(await tab.inputValue("#wWalletCap"),"1");
    await tab.click('[data-quote="0"]');
    await tab.click('[data-fill="0"]');
    assert.equal(await tab.locator(".w-preview-only").count(),0);
    await tab.click('[data-step="2"] button');
    assert(!await tab.locator("#wHand").isChecked());
    await tab.click('[data-venue="1"]');
    assert.match(await tab.innerText(".wg-pool"),/Lean AMM v1/);
    await tab.waitForSelector("#ecPoolSimulator:visible");
    assert.match(await tab.innerText("#ecQuote"),/Market cap after/);
    const quote=await tab.innerText("#ecQuote");
    await tab.click("#ecPoolPlot");
    assert.notEqual(await tab.innerText("#ecQuote"),quote);
    await tab.click('[data-lp="1"]');
    assert.match(await tab.innerText(".wg-pool"),/can withdraw/);
    await tab.click('[data-lp="2"]');
    assert.match(await tab.innerText(".wg-pool"),/burned/);
    await fit("pool");
    await tab.click('[data-step="1"] button');
    await tab.fill("#wWalletCap","2");
    await tab.click("#wSave");
    await tab.waitForSelector("#wResume");
    await go("/new");
    assert.equal(await tab.inputValue("#tName"),"");
    await tab.click("#wResume");
    assert.equal(await tab.inputValue("#tName"),"River");
    assert.equal(await tab.inputValue("#wResearchAddress"),"");
    await tab.click('[data-step="1"] button');
    assert.equal(await tab.inputValue("#wWalletCap"),"2");
    assert.equal(await tab.inputValue("#wHard"),"20");
    await fit("draft");
    await tab.click('[data-step="3"] button');
    assert(await tab.locator("#wGo").isDisabled());
    tab.once("dialog",d=>d.accept());
    await tab.click("#wRemove");
    assert.equal(await tab.locator("#wResume").count(),0);
    await tab.check("#wAck");
    await tab.click("#wPriceJump");
    await tab.waitForSelector("#wSoft");
    const draft = {v:3,cluster:"mainnet-beta",quote:1,fill:1,soft:"2.2",hard:"5",walletCap:"1",
      venue:1,lp:2,lpTo:"me",lpOther:"",tier:null,start:now+200000,end:now+400000,
      teamPct:"0",team:"",dfee:"1",anti:false,aStart:"25",aMin:"10",dyn:false,qOnly:true,
      tm:{mode:"new",name:"Example",symbol:"EX",decimals:"6",supply:"1000000000",uri:""}};
    await go("/");
    await go("/new#draft="+Buffer.from(JSON.stringify(draft)).toString("base64url"));
    assert(await tab.locator("#tGo").isDisabled());
    await tab.click('[data-step="1"] button');
    assert.equal(await tab.inputValue("#wWalletCap"),"1");
    assert.match(await tab.innerText("#pricePreview"),/2\.2 USDC/);
    await tab.click("#wSave");
    await go("/new");
    await tab.click("#wResume");
    assert.match(await tab.innerText(".w-preview-only"),/USDC/);
    await tab.click('[data-step="3"] button');
    await tab.check("#wAck");
    assert(await tab.locator("#wGo").isDisabled());
    await tab.evaluate(()=>sessionStorage.setItem("published","1"));
    await go("/");
    await tab.click('[data-stage="filled"]');
    assert.equal(await tab.locator(".lcard").count(),1);
    assert.match(await tab.innerText(".lcard"),/Launch from/);
    await tab.waitForFunction(()=>document.querySelector(".lcard .fl-fdv")?.textContent==="≈ $19.11");
    await fit("filledList");
    const unlocked = tile("filled").locator("button[data-sale-warning]");
    const lpWarning = await panelFor(unlocked);
    await disclosure(unlocked,lpWarning,false);
    await unlocked.click();
    await disclosure(unlocked,lpWarning,true);
    assert.match(await lpWarning.innerText(),/withdraw|unlocked/i);
    await go("/"+pending.launch);
    assert.equal(await tab.locator("#lHandover").count(),0,"A wallet receiving unlocked LP is not a protocol");
    assert.equal(await tab.locator("#lProtocolLp").count(),0);
    assert.equal(await tab.locator(".msg.bad.lprotob").count(),1);
    assert.match(await tab.innerText("#launch"),/withdraw the pool's liquidity/);
    assert.match(await tab.innerText(".you"),/Deposits have stopped/);
    assert.match(await tab.innerText(".you .lv-timing"),/First come/);
    assert.match(await tab.innerText("#ecStatus"),/scheduled close/);
    for (const action of ["#lContribute","#lFinalize","#lPrepare","#lPreviewAmount","#ecSoft"]) {
      assert.equal(await tab.locator(action).count(),0,action);
    }
    assert.doesNotMatch(await tab.textContent("#lDetails"),/LeanLaunch\.Proofs|dispatchNF/);
    assert.match(await tab.textContent(".sale-verification"),/Timing and deposits\s*Unconfirmed/);
    assert.equal(await tab.locator('#lDetails a[href*="SCHEDULED.md"]').count(),0,"an unrelated scheduled build cannot inherit proofs");
    await fit("filledDetail");
    if (width===375) {
      fxAge=181000;
      await go("/"+pending.launch);
      await tab.waitForFunction(()=>document.querySelector(".ec-small").textContent.includes("USDC/USD unavailable"));
      assert.equal(await tab.innerText(".lfacts .fl-fdv"),"19.5 USDC");
      assert.equal(await tab.locator("#ecValues strong").nth(3).innerText(),"19.5 USDC");
      fxAge=0;
    }
    await go("/mine");
    assert.match(await tab.innerText('.lmyrow[href$="'+pending.launch+'"]'),/Deposits closed\. Launch from/);
    await fit("filledReceipt");
    await go("/new");
    await tab.click('[data-step="1"] button');
    await tab.click('[data-quote="1"]');
    await tab.click('[data-fill="1"]');
    assert.equal(await tab.locator(".w-preview-only").count(),0);
    await tab.fill("#wWalletCap","1");
    await tab.waitForSelector(".w-preview-only"); // Capped release has a different pin.
    await tab.evaluate(()=>sessionStorage.setItem("published","all"));
    const protocolCard=saleLink(protocolLp);
    if(width===375){
      await tab.evaluate(()=>sessionStorage.setItem("protocolLp","mutable"));
      await go("/");
      await tab.waitForFunction(()=>window.lpHeadersRead);
      assert.match(await protocolCard.innerText(),/LP unlocked/i);
      await go("/"+protocolLp.launch);
      await tab.waitForFunction(()=>window.lpHeadersRead);
      assert.equal(await tab.locator("#lProtocolLp").count(),0,"A Directory listing alone cannot confer the Protocol LP label");
      assert.equal(await tab.locator(".msg.bad.lprotob").count(),1);
    }
    await tab.evaluate(()=>sessionStorage.setItem("protocolLp","frozen"));
    await go("/");
    await protocolCard.getByText(/Protocol LP/i).waitFor();
    assert.match(await protocolCard.innerText(),/unlocked/i);
    await fit("protocol LP tile");
    await go("/"+protocolLp.launch);
    const lpPanel=tab.locator("details#lProtocolLp"), lpSummary=lpPanel.locator(":scope > summary");
    assert.match(await lpSummary.innerText(),/Protocol LP.*frozen program.*unlocked/is);
    await lpSummary.click();
    const lpText=await lpPanel.innerText();
    assert.match(lpText,/Protocol LP/i);
    assert.match(lpText,/frozen/i);
    assert.match(lpText,/unlocked/i);
    assert.match(lpText,/no launch hash pin|not pinned/i);
    assert(await lpPanel.locator('a[href$="/p/'+lpProgram+'/mainnet-beta"]').isVisible());
    assert.equal(await tab.locator("#lHandover,.msg.bad.lprotob").count(),0);
    await fit("protocol LP detail");
    await tab.evaluate(()=>sessionStorage.removeItem("protocolLp"));
    await go("/"+handover.launch);
    const panel=tab.locator("details#lHandover"), summary=panel.locator(":scope > summary");
    const handoverRow=key=>panel.locator('[data-handover="'+key+'"]');
    assert.match(await summary.innerText(),/Protocol handover/i);
    assert.equal(await tab.locator("#lProtocolLp").count(),0);
    assert.equal(await panel.evaluate(el=>el.open),false);
    assert.equal(await tab.locator(".msg.bad.lprotob").count(),0);
    assert.doesNotMatch(await panel.textContent(),/can mint more tokens|can withdraw the pool's liquidity/i);
    if(width===375)await summary.tap();
    else {await summary.focus();await tab.keyboard.press("Enter");}
    await handoverRow("upgrade").waitFor();
    assert.match(await handoverRow("upgrade").innerText(),/revoked/i);
    assert.match(await handoverRow("hash").innerText(),/matches pinned deployment/i);
    assert.match(await handoverRow("mint").innerText(),/pending protocol handover/i);
    assert.match(await handoverRow("liquidity").innerText(),/protocol-managed.*unlocked/is);
    assert.match(await handoverRow("allocation").innerText(),/400,000/);
    await handoverRow("build").getByText("Unverified",{exact:true}).waitFor();
    assert.equal(await panel.getAttribute("data-state"),"normal","Unverified source is distinct from a pin mismatch");
    assert.equal(await panel.locator('a[href$="/p/'+router+'/mainnet-beta"]').count(),1);
    assert.equal(await panel.locator('a[href="https://verify.osec.io/status/'+router+'"]').count(),1);
    assert((await panel.innerText()).includes(allocationHash));
    await fit("protocol handover");
    await summary.focus();
    await tab.evaluate(()=>window.refreshFixture());
    assert(await panel.evaluate(el=>el.open),"Refreshing preserves the disclosure");
    assert(await summary.evaluate(el=>el===document.activeElement),"Refreshing preserves keyboard focus");
    await tab.evaluate(changeCode=>window.refreshFixture({changeCode}),routerData);
    assert.equal(await panel.getAttribute("data-state"),"failed","A real pin mismatch is prominently flagged");
    assert.match(await handoverRow("hash").innerText(),/hash differs/i);
    await fit("protocol mismatch");
    verifiedBuild=true;
    await go("/"+handedOver.launch);
    await summary.click();
    await handoverRow("build").getByText("Verified",{exact:true}).waitFor();
    assert.match(await handoverRow("mint").innerText(),/protocol-controlled/i);
    await tab.evaluate(revokeMint=>window.refreshFixture({revokeMint}),handedOver.mint);
    assert.match(await handoverRow("mint").innerText(),/revoked/i,"Read live authority after the post-launch revocation");
    await go("/");
    await tab.selectOption("#lOrder","funded");
    await tab.click('[data-stage="open"]');
    assert((await firstLink()).includes(almost.launch),"Highest fraction of the cap first");
    await fit("funding sort");
    await go("/check");
    const groups=tab.locator("#checkRows .launch-releases");
    assert.equal(await groups.count(),2);
    assert.equal(await groups.first().locator(".lprog").count(),6);
    assert.equal(await groups.first().locator('a[href$="SCHEDULED.md#mainnet-releases"]').count(),1);
    assert.equal(await groups.first().locator('a[href$="SCHEDULED.md#reproduce-and-review"]').count(),1);
    assert.equal(await groups.last().locator(".lprog").count(),6);
    assert.equal(await groups.first().locator("small",{hasText:/^Wallet limit$/}).count(),3);
    await fit("programs");
    await go("/new#draft="+Buffer.from(JSON.stringify(draft)).toString("base64url"));
    const expectProgram=async pin=>assert((await tab.textContent("#wResearchDefault")).endsWith(pin.program));
    for (const venue of [1,2,3]) {
      const key=["","amm","cpmm","damm"][venue];
      await tab.click('[data-step="2"] button');
      await tab.click('[data-venue="'+venue+'"]');
      await tab.click('[data-step="1"] button');
      assert.equal(await tab.getAttribute('[data-quote="1"]',"aria-pressed"),"true");
      assert.equal(await tab.getAttribute('[data-fill="1"]',"aria-pressed"),"true");
      assert.equal(await tab.inputValue("#wWalletCap"),"1");
      assert.match(await tab.innerText("#wWalletNote"),/One limit per wallet/);
      assert.doesNotMatch(await tab.innerText("#wPanel"),/Preview only|Wallet limit preview|USDC · Preview/i);
      await expectProgram(scheduled.capped[key]);
      await tab.click("#wNoLimit");
      assert.equal(await tab.locator(".w-preview-only").count(),0);
      await expectProgram(scheduled[key]);
      await tab.click('[data-fill="0"]');
      await expectProgram(scheduled[key]); // USDC proportional
      await tab.click('[data-quote="0"]');
      await expectProgram(legacy[key]);    // SOL proportional
      await tab.click('[data-fill="1"]');
      await expectProgram(scheduled[key]); // SOL first come
      await tab.click('[data-quote="1"]');
      await tab.fill("#wWalletCap","1");
      await tab.waitForSelector("#wNoLimit");
    }
    await tab.click('[data-adjust="soft1"]');
    assert.equal(await tab.inputValue("#wSoft"),"3.2");
    await tab.click('[data-adjust="soft-1"]');
    assert.equal(await tab.inputValue("#wSoft"),"2.2");
    await fit("scheduledSale");
    await go("/"+capped.launch);
    assert.deepEqual(await tab.evaluate(()=>window.receiptScans),[]);
    await tab.click("#lMax");
    assert.equal(await tab.inputValue("#lAmount"),"2.500001");
    assert.match(await tab.innerText("#lEst"),/2\.500001 USDC/);
    assert.match(await tab.innerText(".you"),/Launch can start from/);
    assert(await tab.locator("#lContribute").isEnabled());
    assert.equal(await tab.locator("#lFinalize").count(),0);
    await tab.fill("#lAmount","2.500002");
    assert.match(await tab.innerText("#lEst"),/up to 2\.500001 USDC/);
    await fit("scheduledWalletLimit");
    await go("/"+almost.launch);
    assert.deepEqual(await tab.evaluate(()=>window.receiptScans),[scheduled.amm.program]);
    await tab.click("#lMax");
    assert.equal(await tab.inputValue("#lAmount"),"1");
    assert.match(await tab.innerText("#lEst"),/Only 0\.000001 USDC fits/);
    await fit("scheduledLastFill");
    await go("/"+ready.launch);
    assert.equal(await tab.locator("#lContribute").count(),0);
    assert(await tab.locator("#lFinalize").isEnabled());
    assert.match(await tab.innerText(".you"),/5% of the USDC/);
    await fit("scheduledFinalize");
    await tab.evaluate(p=>sessionStorage.setItem("unavailable",p),scheduled.capped.damm.program);
    await go("/");
    assert.match(await tab.innerText("#lResults"),/list may be incomplete/);
    assert.equal(await tab.locator(".lcard").count(),6);
    await tab.evaluate(()=>{sessionStorage.setItem("native","yes");sessionStorage.removeItem("unavailable");});
    const nativeDraft={...draft,v:4,venue:4,lp:0,qOnly:false};
    await go("/new#draft="+Buffer.from(JSON.stringify(nativeDraft)).toString("base64url"));
    await tab.click('[data-step="2"] button');
    assert.equal(await tab.locator('[data-venue="1"]').count(),0);
    const marks=await tab.locator("[data-venue] .pool-mark").evaluateAll(nodes=>nodes.map(img=>[img.getAttribute("alt"),img.getAttribute("src")]));
    assert.equal(marks.length,4);
    assert.equal(new Set(marks.map(([,src])=>src)).size,3);
    assert.ok(marks.every(([alt,src])=>alt==="" && src && src!=="undefined"));
    assert.equal(await tab.getAttribute('[data-venue="4"]',"aria-pressed"),"true");
    assert.match(await tab.innerText("#wPanel"),/Lean AMM v2 can be upgraded/);
    assert.equal(await tab.locator('[data-lp="2"]').count(),0);
    await tab.click('[data-lp="1"]');
    assert.match(await tab.innerText(".wg-pool"),/can withdraw/);
    await fit("nativePool");
    await tab.click('[data-split="custom"]');
    await tab.fill("#wContributor","70");
    await tab.waitForFunction(()=>document.querySelector("#wPoolPct")?.value==="30%");
    assert.match(await tab.innerText("#wProblems"),/Custom token splits are unavailable/);
    await tab.click('[data-split="auto"]');
    await tab.click('[data-venue="5"]');
    assert.match(await tab.innerText("#wPanel"),/19 bins span/);
    await tab.click('[data-bin="50"]');
    await tab.fill("#wDLFee","0.35");
    await tab.click('[data-lp="0"]');
    assert.equal(await tab.inputValue("#wDLFee"),"0.35");
    assert.equal(await tab.getAttribute('[data-bin="50"]',"aria-pressed"),"true");
    assert.equal(await tab.locator('[data-lp="2"]').count(),0);
    await fit("dlmmPool");
    await tab.click('[data-venue="4"]');
    await tab.click('[data-lp="1"]');
    assert.match(await tab.innerText(".nf-preview"),/0.75% LP · 0.25% protocol/);
    await tab.click("#nf-preview");
    await tab.click('[data-nf-rate="0.25"]');
    assert.match(await tab.innerText(".nf-preview"),/0.125% LP · 0.125% protocol/);
    assert.match(await tab.innerText("#wPanel"),/in preview/);
    await tab.click("#nf-reset");
    // The UI edits percentages. The program reads basis points only after conversion.
    assert(!await tab.isChecked("#wHand"));
    await tab.click("#pAdv summary");
    await tab.check("#wHand");
    assert.equal(await tab.inputValue("#wBps"),"90");
    assert.match(await tab.innerText(".wg-pool"),/90% of accepted USDC/);
    assert.match(await tab.innerText("#pAdv"),/5% fee, 90% to the pool and 5% to the protocol/);
    assert.doesNotMatch(await tab.innerText("#wProblems"),/pool's share of the raise/);
    if (width === 375) {
      await tab.fill("#wBps","9000");
      await tab.waitForFunction(()=>document.getElementById("wProblems").textContent.includes("pool's share of the raise"));
      assert.equal(await tab.inputValue("#wBps"),"9000");
      assert.doesNotMatch(await tab.innerText("#wPanel"),/9000(?:\.00)?%|-[0-9.]+%/);
      await tab.fill("#wBps","87.25");
      await tab.waitForFunction(()=>document.querySelector(".wg-pool").textContent.includes("87.25%"));
      assert.match(await tab.innerText("#pAdv"),/7\.75% to the protocol/);
      await tab.uncheck("#wHand");
      await tab.check("#wHand");
      assert.equal(await tab.inputValue("#wBps"),"87.25");
    }
    await tab.uncheck("#wHand");
    assert.match(await tab.innerText(".wg-pool"),/95% of accepted USDC/);
    await tab.click('[data-step="1"] button');
    await expectProgram(nativeCap);
    assert.match(await tab.innerText("#wPanel .lv-timing"),/recommend 24–48 hours/);
    // Without an instant release, a launch must never select the dated program.
    await tab.click('[data-opening="instant"]');
    assert.match(await tab.innerText("#wProblems"), /no verified program for instant/);
    assert.match(await tab.innerText("#wPanel .lv-timing"),/No advance notice/);
    assert(!(await tab.textContent("#wResearchDefault")).includes(nativeCap.program));
    await tab.click('[data-opening="scheduled"]');
    await expectProgram(nativeCap);
    await tab.click("#wNoLimit");
    await tab.click('[data-fill="0"]');
    await tab.click('[data-quote="0"]');
    await expectProgram(nativePin);
    await go("/"+native.launch);
    assert.equal(await tab.locator("#lFinalize,#lPrep,#lAlt").count(),0);
    assert(await tab.locator("#lNative").isEnabled());
    assert.match(await tab.innerText(".you"),/lose the preparation rent/);
    assert.match(await tab.innerText("#launch"),/Lean AMM v2 can be upgraded/);
    await fit("nativeFinalize");
    await go("/"+pending.launch);
    assert.equal(await tab.locator("#lNative").count(),0);
    assert.match(await tab.innerText("#launch"),/Lean AMM v1/);
    const terms = encodeV2Fees({cliff:30000000n,schedule:1,periods:5n,reduction:5000000n,frequency:60n,byTime:true,
      mode:2,compound:2500,activationDelay:3600n,virtualA:1300000n,virtualB:1000000n,adjustable:true,
      dynamic:true,filter:30,decay:120,dynamicReduction:5000,maxVolatility:10000,control:50});
    const custom = {...nativeDraft,v:5,lp:1,customToken:true,mintMode:2,walletCapBps:200,ammV2Fees:Buffer.from(terms).toString("base64url"),
      tm:{...nativeDraft.tm,extensions:{permanentDelegate:creator,freezeAuthority:user,transferHook:nativePin.program,
        transferHookAuthority:capped.launch,transferFee:{authority:user,withdrawAuthority:ready.launch,bps:125,maxFee:"13000"}}}};
    delete custom.walletCap;
    const customLink = "/new#draft="+Buffer.from(JSON.stringify(custom)).toString("base64url");
    await go(customLink);
    assert(await tab.locator("#tGo").isDisabled());
    assert.equal(await tab.inputValue("#tc-rate"),"1.25");
    assert.equal(await tab.inputValue("#tc-permanentDelegate"),creator);
    for (const key of [creator,user,nativePin.program,capped.launch,ready.launch]) assert((await tab.innerText(".token-powers")).includes(key));
    await fit("creatorToken");
    await tab.click('[data-step="1"] button');
    assert.equal(await tab.inputValue("#wWalletPct"),"2");
    assert.match(await tab.innerText("#wWalletNote"),/0.044 USDC at open · 0.1 USDC/);
    await tab.click('[data-step="2"] button');
    assert.equal(await tab.inputValue("#nf-rate"),"3");
    assert.match(await tab.innerText(".nf-preview"),/3% → 0.5% linear/);
    assert.equal(await tab.inputValue("#nf-virtualA"),"1300000");
    await fit("creatorPool");
    await tab.click("#wSave");
    await go("/new");
    await tab.click("#wResume");
    assert.equal(await tab.inputValue("#tc-transferHookAuthority"),capped.launch);
    await tab.click('[data-step="2"] button');
    assert.equal(await tab.inputValue("#nf-compound"),"25");
    if (creatorBuilds.length) {
      await tab.evaluate(()=>sessionStorage.setItem("creator","yes"));
      const legacyFees=encodeV2Fees({cliff:3_000_000n,mode:0});
      const oldDraft={...custom,ammV2Fees:Buffer.from(legacyFees).toString("base64url")};
      await go("/");
      await go("/new#draft="+Buffer.from(JSON.stringify(oldDraft)).toString("base64url"));
      assert.match(await tab.innerText("#launch"),/choose the raise token/);
      await tab.click('[data-step="2"] button');
      assert.equal(await tab.inputValue("#nf-rate"),"0.3");
      assert.equal(await tab.locator('[data-nf-pick="mode:0"]').count(),0);
      assert.equal(await tab.locator('[data-nf-pick^="mode:"][aria-pressed=true]').count(),0);
      await tab.click('[data-nf-pick="mode:1"]');
      assert.match(await tab.innerText(".nf-preview"),/LP and protocol fees accrue in/);
      assert.doesNotMatch(await tab.innerText("#launch"),/choose the raise token/);
      assert.equal(await tab.inputValue("#nf-rate"),"0.3");
      await go("/new");
      await tab.click('[data-step="1"] button');
      assert.equal(await tab.inputValue("#wWalletPct"),"2");
      await expectProgram(creatorBuilds[1]);
      await tab.click('[data-step="2"] button');
      assert.equal(await tab.getAttribute('[data-nf-pick="mode:1"]',"aria-pressed"),"true");
      assert.equal(await tab.locator('[data-nf-pick="mode:0"]').count(),0);
      await tab.click('[data-split="custom"]');
      await tab.fill("#wContributor","70.25");
      await tab.waitForFunction(()=>document.querySelector("#wPoolPct")?.value==="29.75%");
      await expectProgram(splitBuild);
      await fit("customSplit");
      await tab.click('[data-step="1"] button');
      await tab.click('[data-opening="instant"]');
      await expectProgram(instantBuilds.ammV2Fees);
      assert.equal(await tab.locator("#wStart,#wEnd").count(),0);
      assert.match(await tab.innerText("#wInstantNote"),/no pre-opening cancellation/i);
      await tab.click('[data-hours="24"]');
      assert.equal(await tab.inputValue("#wHours"),"24");
      assert.match(await tab.innerText("#wSum"),/Immediately/);
      assert.match(await tab.innerText("#wSum"),/1 day/);
      await fit("instantWindow");
      const initialQuote=await tab.getAttribute('[data-quote="1"]',"aria-pressed")==="true"?"1":"0";
      const initialAmounts=[await tab.inputValue("#wSoft"),await tab.inputValue("#wHard")];
      await tab.click('[data-quote="2"]');
      await tab.fill("#wRaiseMint",raise);
      await tab.waitForFunction(()=>document.querySelector("#wRaiseStatus").innerText.includes("8 decimals"));
      await tab.waitForFunction(()=>document.querySelector(".raise-editor").innerText.includes("$1.75"));
      await expectProgram(quoteBuilds.ammV2Fees);
      await tab.fill("#wSoft","10.00000001");await tab.fill("#wHard","20");
      await tab.waitForFunction(()=>document.querySelector(".w-caps").innerText.includes("$35"));
      await fit("custom-raise");
      if(width===375){
        await tab.click("#wSave");await go("/new");await tab.click("#wResume");
        await tab.click('[data-step="1"] button');
        await tab.waitForFunction(()=>document.querySelector("#wRaiseStatus").innerText.includes("8 decimals"));
        assert.equal(await tab.inputValue("#wSoft"),"10.00000001");
        await tab.fill("#wRaiseMint",taxMint);
        await tab.waitForFunction(()=>document.querySelector("#wRaiseStatus").innerText.includes("1.5%"));
        assert.match(await tab.innerText("#wRaiseStatus"),/Mint authority/);
        await expectProgram(extendedPin);
        await tab.fill("#wRaiseMint",hookMint);
        await tab.waitForFunction(()=>document.querySelector("#wRaiseStatus").innerText.includes("Hook authority"));
        assert.match(await tab.innerText("#wRaiseStatus"),/Transfer hook/);
        await expectProgram(extendedPin);
        await fit("hook-and-authority");
        await tab.fill("#wRaiseMint",t22Mint);
        await tab.waitForFunction(()=>document.querySelector("#wRaiseStatus").innerText.includes("Lean AMM v2 only"));
        await tab.click('[data-step="2"] button');
        for(const id of [2,3,5]){
          const btn=tab.locator('[data-venue="'+id+'"]');
          assert(await btn.isDisabled());
          assert.match(await btn.innerText(),/Token-2022/);
        }
        assert(await tab.locator('[data-venue="4"]').isEnabled());
        await tab.click('[data-step="1"] button');
        await tab.fill("#wRaiseMint",usdc);
        await tab.waitForFunction(()=>document.querySelector("#wRaiseStatus").innerText.includes("Choose USDC"));
        await tab.fill("#wRaiseMint",raise);
        await tab.waitForFunction(()=>document.querySelector("#wRaiseStatus").innerText.includes("8 decimals"));
      }
      await tab.click('[data-quote="'+initialQuote+'"]');
      if(width===375){await tab.fill("#wSoft",initialAmounts[0]);await tab.fill("#wHard",initialAmounts[1]);}
      await expectProgram(instantBuilds.ammV2Fees);
      if (width===375 || width===1344) {
        for (const hours of ["23.99","721"]) {
          await tab.fill("#wHours",hours);
          await tab.waitForFunction(()=>document.querySelector("#wProblems").textContent.includes("24 to 720 hours"));
          await tab.fill("#wHours","720");
          await tab.waitForFunction(()=>!document.querySelector("#wProblems").textContent.includes("24 to 720 hours"));
          assert.match(await tab.innerText("#wSum"),/30 days/);
        }
        await tab.click('[data-hours="24"]');
      }
      await tab.click("#wSave");
      await go("/new");
      await tab.click("#wResume");
      await tab.click('[data-step="1"] button');
      assert.equal(await tab.inputValue("#wHours"),"24");
      await expectProgram(instantBuilds.ammV2Fees);
      await tab.click('[data-opening="scheduled"]');
      await expectProgram(splitBuild);
      await tab.click('[data-step="2"] button');
      assert.equal(await tab.inputValue("#wContributor"),"70.25");
      await tab.fill("#wContributor","100");
      await tab.waitForFunction(()=>document.getElementById("wProblems").innerText.includes("99.99%"));
      await tab.click('[data-split="auto"]');
      await tab.click('[data-step="1"] button');
      await tab.click('[data-wallet-mode="off"]');
      await expectProgram(creatorBuilds[0]);
      await tab.click('[data-wallet-mode="fixed"]');
      await tab.fill("#wWalletCap","1");
      await tab.waitForSelector("#wNoLimit");
      await expectProgram(creatorBuilds[1]);
      await go("/");
      await go(customLink);
      assert(await tab.locator("#tGo").isEnabled());
      await tab.click('[data-step="2"] button');
      assert.equal(await tab.locator("#nf-reset").count(),0);
      await tab.click('[data-nf-pick="schedule:2"]');
      assert.equal(await tab.inputValue("#nf-exponential"),"10");
      await tab.click('[data-step="3"] button');
      assert.match(await tab.textContent("#wPanel"),/exponential/);
      await fit("creatorReview");
      await tab.click('[data-step="1"] button');
      await tab.click('[data-opening="instant"]');
      await tab.click('[data-hours="168"]');
      await expectProgram(instantBuilds.ammV2Fees);
      await tab.click('[data-step="3"] button');
      const review=await tab.textContent("#wPanel");
      assert.match(review,/immediately on announcement/i);
      assert.match(review,/7 days after announcement/);
      assert.match(review,/2 days after closing/);
      assert.doesNotMatch(review,/1970|Before the sale opens/);
      await fit("instantReview");
      if (width===375 || width===1344) {
        await tab.click('[data-step="2"] button');
        for (const [id,key] of [[2,"cpmm"],[3,"damm"],[5,"dlmm"],[4,"ammV2Fees"]]) {
          await tab.click('[data-venue="'+id+'"]');
          await expectProgram(instantBuilds[key]);
        }
        await tab.click('[data-step="1"] button');
        await tab.click('[data-opening="scheduled"]');
        const localDate = seconds => {
          const date=new Date(seconds*1000);
          return new Date(date.getTime()-date.getTimezoneOffset()*60000).toISOString().slice(0,16);
        };
        const opens=now+3600;
        await tab.fill("#wStart",localDate(opens));
        await expectProgram(instantBuilds.ammV2Fees);
        await tab.fill("#wEnd",localDate(opens+86340));
        assert.match(await tab.innerText("#wProblems"),/at least 24 hours/);
        await tab.click('[data-len="1"]');
        assert.doesNotMatch(await tab.innerText("#wProblems"),/at least 24 hours/);
        await tab.click('[data-open="2"]');
        await expectProgram(creatorBuilds[1]);
      }
    }
    assert.deepEqual(errors,[]);
    console.log(width+"px passed Fair Launch discovery, unfilled filters, warning disclosures, protocol handover, watch, alarm, duplicate mint, buyer forecast, creator history, draft resume, read-only proof links, launch economics, scheduled USDC limits, sellout and native AMM v2 settlement");
    await tab.close();
  }
} finally { await browser.close(); }
