// Build first. Intercept the entire browser context, including listing writes.
import assert from "node:assert/strict";
import {readFile} from "node:fs/promises";
import {gunzipSync} from "node:zlib";
import {createHash} from "node:crypto";
import {checkPackage, readTar} from "../src/pkg.js";
import {packageCitation} from "../src/programSource.js";
import {resolve,headers} from "./site.mjs";
import {DEV,DEV_FREE} from "../src/devnet.js";
const {chromium}=await import(process.env.PLAYWRIGHT_CORE||"playwright-core");
const main="https://leanclient.app", proofs="https://proofs.leanclient.app";
const directory=proofs+"/devnet/directory", address=DEV.market;
const settings={cluster:DEV.cluster,market_program:DEV.market,config:DEV.config,checker:DEV.checker,
  lean_mint:DEV.mint,receipt_key:DEV.receipt,checking:"open",devnet:{version:1,free_version:1,free_enabled:true},
  delay:60,reveal_window:300,refuse_after:600,environments:[{name:DEV.environment,digest:DEV.digest,env_hash:DEV_FREE.envHash}]};
const program={address,description:"Written in Rattle. Two signed accounts",cluster:"devnet",name:"Example program",listed_at:1700000000,records_here:true,
  counts:{bytecode:0,source:0,model:0,stale:0,flagged:0},facts:{frozen:"upgradeable",read_slot:22,read_at:1700000000},
  properties:[],free_proofs:[],bounties:[],builds:[],free_count:0,build_match:"unknown"};
const browser=await chromium.launch({args:["--disable-dev-shm-usage"]});
try {
  for(const width of [320,1280]){
    const ctx=await browser.newContext({viewport:{width,height:900},serviceWorkers:"block",reducedMotion:"reduce"});
    const posts=[],errors=[];
    await ctx.route("**/*",async route=>{
      const req=route.request(),url=new URL(req.url()),home=url.origin,path=url.pathname;
      if(req.method()==="POST") {
        posts.push([home,path,req.postDataJSON().cluster,req.postDataJSON().address,req.postDataJSON().description]);
        return route.fulfill({json:{program}});
      }
      if(home===DEV.api){
        if(path==="/api/config") return route.fulfill({json:settings});
        if(path==="/api/programs") return route.fulfill({json:{programs:[program]}});
        if(path==="/api/programs/"+address && url.search==="?cluster=devnet") return route.fulfill({json:{program,also:[]}});
        return route.abort();
      }
      if(home!==main && home!==proofs) return route.abort();
      if(path.startsWith("/api/")) return route.fulfill({json:{programs:[]}});
      const file=path.startsWith("/proof-assets/") ? path.slice("/proof-assets".length) :
        home===main && req.isNavigationRequest() ? "/client-proofs.html" : path;
      if(file==="/config.js") return route.fulfill({contentType:"application/javascript",
        body:"window.LPM="+JSON.stringify({api:DEV.api,cluster:"mainnet-beta",verify:{"mainnet-beta":["https://reader.test/1","https://reader.test/2"]}})});
      const asset=resolve(url.hostname,file);
      return asset?.file ? route.fulfill({path:asset.file,contentType:asset.type,headers}) : route.abort();
    });
    const page=await ctx.newPage();
    page.setDefaultTimeout(5000);
    page.on("pageerror",e=>errors.push(e.name));
    const fit=async()=>assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth<=innerWidth+1),"viewport "+width);
    const field=async cluster=>{
      await page.waitForSelector("#list[open] #lpAddr");
      assert.equal(await page.inputValue("#lpCluster"),cluster);
      assert.ok(await page.isDisabled("#lpCluster"));
      await fit();
    };
    await page.goto(main+"/proofs");
    await page.click("#view-dir > .proof-network a");
    await page.waitForURL(directory);
    assert.ok(await page.isHidden("#ammFeature"));
    await page.click(".add-program");
    await field("devnet");
    assert.equal(page.url(),directory+"#list");
    await page.fill("#lpAddr",address);
    await page.selectOption("#lpLanguage","Rattle");
    await page.fill("#lpDesc","Two signed accounts");
    await page.click("#lpGo");
    await page.waitForURL(proofs+"/devnet/p/"+address+"/devnet");
    await page.click('#program a[href^="/devnet/directory/submit?program="]');
    await page.waitForSelector("#fpProgram");
    assert.equal(await page.inputValue("#fpProgram"),address);
    assert.equal(await page.getAttribute("#fpProgramLink","href"),"/devnet/p/"+address+"/devnet");
    assert.ok(await page.isHidden("#fpPause"));
    const manifest=JSON.parse(await page.textContent("#fpManifest"));
    assert.equal(manifest.cluster,"devnet");
    assert.equal(manifest.program,address);
    assert.equal(await page.inputValue("#fpLanguage"),"Rattle");
    assert.match(await page.textContent("#fpHint"),/AnTT/);
    await page.click('[data-example="quota"]');
    assert.match(await page.inputValue("#fpStatement"),/def transfer/);
    assert.match(await page.inputValue("#fpSolution"),/Solution.target/);
    await page.locator("#fpConsent").check();
    await page.click("#fpRef summary");
    await page.fill("#fpRepo","https://github.com/owner/repo");
    assert.equal(await page.isChecked("#fpConsent"),false);
    await page.click("#fpStatementDownload");
    assert.match(await page.textContent("#fpNotice"),/40-character/);
    await page.fill("#fpCommit","a".repeat(40));
    const bytes=Buffer.from("local-only-source-file");
    await page.setInputFiles("#fpLocal",{name:"quota.rt",mimeType:"text/plain",buffer:bytes});
    const sha=createHash("sha256").update(bytes).digest("hex");
    await page.waitForFunction(hash=>document.querySelector("#fpDigest").textContent.includes(hash),sha);
    await page.fill("#fpPath","src/quota.rt");
    const [download]=await Promise.all([page.waitForEvent("download"),page.click("#fpStatementDownload")]);
    const unpacked=gunzipSync(await readFile(await download.path()));
    assert(!unpacked.includes(bytes));
    const pkg=await checkPackage(readTar(unpacked));
    assert.deepEqual(packageCitation(pkg),{language:"Rattle",repo:"https://github.com/owner/repo",commit:"a".repeat(40),path:"src/quota.rt",sha256:sha});
    await fit();
    if(process.env.SCREEN_DIR)await page.screenshot({path:process.env.SCREEN_DIR+"/source-"+width+".png"});
    await page.click("#fpClear");
    assert.equal(await page.inputValue("#fpPath"),"");
    assert.equal(await page.textContent("#fpDigest"),"");
    await page.fill("#fpStatement","def Bounty.Target : Prop := True");
    await page.fill("#fpSolution","theorem solution : Bounty.Target := trivial");
    await fit();
    await page.click("#view-free .proof-network a");
    await page.waitForURL(main+"/directory/submit");
    await page.waitForSelector("#fpProgram");
    assert.equal(await page.inputValue("#fpProgram"),"");
    assert.equal(await page.inputValue("#fpLanguage"),"");
    await page.selectOption("#fpLanguage","Lean");
    assert.match(await page.textContent("#fpHint"),/Reuse/);
    if(process.env.SCREEN_DIR)await page.screenshot({path:process.env.SCREEN_DIR+"/editor-"+width+".png"});
    assert.equal(await page.inputValue("#fpStatement"),"");
    assert.equal(await page.inputValue("#fpSolution"),"");
    assert.equal(JSON.parse(await page.textContent("#fpManifest")).cluster,"mainnet-beta");
    await page.click("#view-free .proof-network a");
    await page.waitForURL(directory+"/submit");
    await page.click('#view-free a[href$="#list"]');
    await field("devnet");
    await page.click("#list .proof-network a");
    await page.waitForURL(main+"/proofs#list");
    await field("mainnet-beta");
    await page.click("#list .proof-network a");
    await field("devnet");
    assert.deepEqual(posts,[[DEV.api,"/api/programs","devnet",address,program.description]]);
    assert.deepEqual(errors,[]);
    await ctx.close();
    console.log("Directory, listing and free proof network selection passed at",width);
  }
} finally { await browser.close(); }
