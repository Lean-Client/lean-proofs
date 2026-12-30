// Offline Chromium harness. No wallet, network, transaction or Lean execution.
import assert from "node:assert/strict";
import {fileURLToPath} from "node:url";
import {build} from "esbuild";
import {addr} from "../../server/test/world.mjs";

const {chromium}=await import(process.env.PLAYWRIGHT_CORE || "playwright-core");
const root=fileURLToPath(new URL("../",import.meta.url));
const bundle={absWorkingDir:root,bundle:true,write:false,target:"es2022",logLevel:"silent"};
const program=addr("controller"),sale=addr("sale"),wrong=addr("unrelated"),recipient=addr("PDA");
const entry=`
import {mountFreeProof} from "./src/freeProof.js";
import {DEV_FREE} from "./src/devnet.js";
import {ACTIVE_VAULT} from "./src/vaultRelease.js";
import {lpStatement} from "./src/lpStatement.js";
import {NATIVE_AMM} from "./src/launchverify.js";
import {readTar} from "./src/pkg.js";
const {sale,program,recipient,launch,mint}=window.fixture;
window.requests=[];
window.signatures=0;
const binary=new Uint8Array(80);
binary.set([127,69,76,70,2,1]);
binary[18]=247;
const panel=document.querySelector("main");
const release=location.pathname.startsWith("/devnet")?DEV_FREE:ACTIVE_VAULT;
mountFreeProof(panel,release,{
  wallet:()=>program,
  connect:()=>{throw Error("Unexpected connection");},
  signMessage:()=>{window.signatures++;throw Error("Unexpected signature");},
  async prepareLp(id,policy){
    window.requests.push([id,policy]);
    if(window.wait)await new Promise(resolve=>window.release=resolve);
    const generated=await lpStatement({sale,launch,mint,program,recipient,venue:NATIVE_AMM,binary,model:{version:3,noCpi:policy==="no-sign"}},policy,true);
    if(window.tamper)generated.buildHash="a".repeat(64);
    return generated;
  },
  async readFile(file){
    const body=file.stream().pipeThrough(new DecompressionStream("gzip"));
    return {entries:readTar(new Uint8Array(await new Response(body).arrayBuffer()))};
  }
});
`;
const js=(await build({...bundle,format:"esm",define:{global:"globalThis"},stdin:{contents:entry,resolveDir:root}})).outputFiles[0].text;
const css=(await build({...bundle,entryPoints:["src/ui.css"],loader:{".svg":"dataurl"}})).outputFiles[0].text;
const browser=await chromium.launch({args:["--disable-dev-shm-usage"]});
const origin="https://local.example.test";
try {
  for(const width of [320,1100]){
    const tab=await browser.newPage({viewport:{width,height:900},serviceWorkers:"block"});
    tab.setDefaultTimeout(3500);
    const errors=[],posts=[];
    tab.on("pageerror",e=>errors.push(e.message));
    await tab.addInitScript(f=>{window.fixture=f;},{sale,program,recipient,mint:addr("token"),launch:addr("launch program")});
    await tab.route("**/*",row=>{
      const req=row.request(), u=new URL(req.url());
      if(req.method()!=="GET")posts.push(req.method());
      if(u.origin!==origin)return row.abort();
      if(u.pathname==="/page.js")return row.fulfill({contentType:"application/javascript",body:js});
      if(u.pathname==="/page.css")return row.fulfill({contentType:"text/css",body:css});
      if(req.isNavigationRequest())return row.fulfill({contentType:"text/html",body:'<!doctype html><link rel="stylesheet" href="/page.css"><main class="wrap"></main><script type="module" src="/page.js"></script>'});
      return row.abort();
    });
    const go=async query=>{
      await tab.goto(origin+"/directory/submit"+query);
      await tab.waitForSelector("#fpLp");
    };
    const fit=async()=>assert.equal(await tab.evaluate(()=>document.documentElement.scrollWidth),width);
    const linked="?lp="+sale+"&policy=no-sign&program="+program;
    await go(linked+"&binary=ignored&source=ignored&url=ignored");
    assert(await tab.isVisible("#fpLpSale"));
    assert.equal(await tab.inputValue("#fpLpSale"),sale);
    assert.equal(await tab.getAttribute("#fpLpGuide","href"),
      "https://leanclient.app/docs?lp="+sale+"&policy=no-sign#lp-proofs");
    assert.deepEqual(await tab.evaluate(()=>window.requests),[]);
    await tab.check("#fpConsent");
    await tab.click("#fpLpPrepare");
    await tab.waitForSelector("#fpLpResult");
    assert.deepEqual(await tab.evaluate(()=>window.requests),[[sale,"no-sign"]]);
    assert.equal(await tab.innerText("#fpLpRecipient"),recipient);
    await tab.click("#fpLpResult summary");
    assert.match(await tab.innerText("#fpLpPreview"),/def (Bounty\.)?Target/);
    await fit();
    const [download]=await Promise.all([tab.waitForEvent("download"),tab.click("#fpLpSave")]);
    assert.equal(download.suggestedFilename(),"lp-statement.tar.gz");
    await tab.click("#fpLpUse");
    await tab.waitForSelector("#fpStatementPreview");
    assert.match(await tab.innerText("#fpStatementPreview"),/program\.so/);
    assert.match(await tab.inputValue("#fpSolution"),/Solution.target/);
    assert.equal(await tab.isChecked("#fpConsent"),false);
    assert(await tab.isDisabled("#fpAction"));
    assert.equal(await tab.evaluate(()=>window.signatures),0);
    await fit();
    await go("?program="+wrong+"&lp="+sale);
    await tab.click("#fpLpPrepare");
    await tab.waitForSelector("#fpLpStatus.bad");
    assert.match(await tab.innerText("#fpLpStatus"),/does not match/);
    assert(await tab.isHidden("#fpLpResult"));
    await go(linked+"&policy=fees");
    assert(await tab.isDisabled("#fpLpPrepare"));
    await go("?template=lp&policy=fees");
    assert(await tab.isVisible("#fpLpSale"));
    assert.equal(await tab.inputValue("#fpLpPolicy"),"fees");
    assert.equal(await tab.inputValue("#fpLpSale"),"");
    await go("");
    assert(await tab.isHidden("#fpLpSale"));
    await tab.click("#fpLp > summary");
    await tab.fill("#fpLpSale",sale);
    await tab.selectOption("#fpLpPolicy","fees");
    await tab.fill("#fpStatement","My statement");
    await tab.fill("#fpSolution","My solution");
    await tab.evaluate(()=>window.tamper=true);
    await tab.click("#fpLpPrepare");
    await tab.waitForSelector("#fpLpStatus.bad");
    assert(await tab.isHidden("#fpLpResult"));
    await tab.evaluate(()=>window.tamper=false);
    await tab.click("#fpLpPrepare");
    await tab.click("#fpLpUse");
    await tab.waitForSelector("#fpStatementPreview");
    assert.equal(await tab.inputValue("#fpProgram"),program);
    assert.equal(await tab.inputValue("#fpSolution"),"My solution");
    await tab.click("#fpLpClear");
    assert.equal(await tab.inputValue("#fpStatement"),"My statement");
    await tab.evaluate(()=>window.wait=true);
    await tab.click("#fpLpPrepare");
    await tab.fill("#fpLpSale",wrong);
    await tab.evaluate(()=>window.release());
    await tab.waitForFunction(()=>!document.querySelector("#fpLpPrepare").disabled);
    assert(await tab.isHidden("#fpLpResult"));
    await tab.goto(origin+"/devnet/directory/submit"+linked);
    assert.equal(await tab.locator("#fpLp").count(),0);
    assert.deepEqual(errors,[]);
    assert.deepEqual(posts,[]);
    await tab.close();
    console.log(width+"px LP proof form passed");
  }
} finally {await browser.close();}
