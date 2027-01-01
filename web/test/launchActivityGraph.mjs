// Standalone graph and timeline with synthetic addresses and no external requests.
import assert from "node:assert/strict";
import {readFile} from "node:fs/promises";
import {b58encode} from "../src/market.js";

const {chromium}=await import(process.env.PLAYWRIGHT_CORE||"playwright-core");
const key=(n,bytes=32)=>b58encode(new Uint8Array(bytes).fill(n));
const stamp=n=>new Date(Date.UTC(2026,11,17,10,0,n)).toISOString();
const tx=n=>({signature:key(n,64),at:stamp(n),slot:395200000+n,instruction:"0",transaction_index:n});
const wallets=Array.from({length:60},(_,i)=>key(30+i));
const source=key(1), other=key(2);
const replay={status:"reconciled",outcome:"settled",opens_at:stamp(0),announced_at:stamp(-86400),
  scheduled_end_at:stamp(86400),settled_at:stamp(86428),announcement:{...tx(3),at:stamp(-86400)},
  first_credit:tx(5),last_credit:tx(17),settlement:{...tx(18),at:stamp(86428)},
  first_claim:{...tx(19),at:stamp(86429)},claims_observed:5,refunds_observed:0,receipts_open:"120",
  gross_base_units:"125000000000",accepted_base_units:"100000000000",excess_base_units:"25000000000",
  recorded_quote_back_base_units:"1000000000",currency:"SOL",quote_decimals:9};
const sample=()=>({read_only:true,cluster:"mainnet-beta",launcher:source,
  history:{status:"reconciled",wallets:200,capacity_rule:"continue_and_refund_excess",replay,
    largest:[{wallet:wallets[0],first:tx(5)}],
    cap_milestones:{10:{...tx(5),seconds:5},50:{...tx(9),seconds:9},100:{...tx(13),seconds:13}}},
  links:{wallets_total:200,wallets_checked:12,sources_checked:2,group_count:2,groups:[source,other].map((from,i)=>({
    source:from,kind:i?"shared":"creator",wallets,recipients:i?60:125,combined_bps:i?1200:6811,
    evidence:{first_deposit_span_seconds:12,similar_first_amounts:true,above_single_wallet_cap:true,
      overlap_wallets:60,single_wallet_cap_base_units:"10000000000"},
    transfers:wallets.slice(0,12).map((to,j)=>({...tx(50+12*i+j),from,to,at:stamp(j-250),
      lamports:"10000000",deposit_lamports:String(j+1)+"000000000",
      first_deposit_base_units:"1000000000",first_deposit_at:stamp(5+j),first_deposit_signature:tx(5+j).signature}))
  }))}});
const moduleSource=await readFile(new URL("../src/launchActivityGraph.js",import.meta.url),"utf8");
const browser=await chromium.launch({args:["--disable-dev-shm-usage"]});
try{
  const page=await browser.newPage({viewport:{width:792,height:1250},serviceWorkers:"block"});
  const errors=[],unexpected=[];
  page.on("pageerror",e=>errors.push(String(e)));
  const origin="https://local.invalid/";
  await page.route("**/*",route=>{
    const url=route.request().url();
    if(url===origin)return route.fulfill({contentType:"text/html",
      body:'<!doctype html><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><main></main><script type="module" src="/app.js"></script>'});
    if(url===origin+"app.js")return route.fulfill({contentType:"text/javascript",
      body:'import {mountActivityGraph} from "./graph.js"; window.mount=data=>{ window.retire?.(); window.retire=mountActivityGraph(document.querySelector("main"),data); };'});
    if(url===origin+"graph.js")return route.fulfill({contentType:"text/javascript",body:moduleSource});
    unexpected.push(url);return route.abort();
  });
  await page.goto(origin);
  const draw=raw=>page.evaluate(r=>window.mount(r),raw);
  await draw(sample());
  const section=page.locator("section"),details=page.locator("details"),nodes=page.locator(".node");
  assert.equal(await nodes.count(),12);
  assert.match(await section.innerText(),/125 recipients/);
  assert.match(await section.innerText(),/12 of 125/);
  assert.match(await section.innerText(),/68.11%/);
  assert.match(await section.innerText(),/highest observed one-wallet limit \(10 SOL\)/);
  assert.match(await section.innerText(),/60 recipients appear/);
  assert.equal(await page.locator(".sample a[href*='/tx/']").count(),2);
  assert.match(await page.locator(".sample").innerText(),/2026-12-17 10:00:05 UTC/);
  assert.match(await details.textContent(),/5s from opening/);
  assert.equal(await page.locator(".sample a[href*='/tx/']").first().getAttribute("href"),"https://solscan.io/tx/"+tx(50).signature);
  await page.locator("summary").click();
  assert.match(await details.innerText(),/First deposit · 10% of hard cap/);
  assert.match(await details.innerText(),/Pro rata contributions/);
  assert.match(await details.innerText(),/5 claims observed/);
  assert.match(await details.innerText(),/25 SOL/);
  assert.match(await details.innerText(),/1 SOL/);
  for(const width of [216,320,375,550,792,1024]){
    await page.setViewportSize({width,height:1700});
    assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth),width);
    const hit=await section.evaluate(s=>[...s.querySelectorAll(".node")].map(b=>{
      const r=b.getBoundingClientRect();
      return b.getRootNode().elementFromPoint(r.x+r.width/2,r.y+r.height/2)===b;
    }));
    assert.ok(hit.every(Boolean),"Each recipient must be independently clickable at "+width);
    if(process.env.GRAPH_SHOTS&&[216,375,792].includes(width))
      await page.screenshot({path:"test/.fair-ui-"+width+".png",fullPage:true});
    await nodes.nth(11).click();
    assert.match(await page.locator(".sample").innerText(),/12 SOL/);
    await page.keyboard.press("ArrowRight");
    assert.equal(await nodes.nth(0).getAttribute("aria-pressed"),"true");
    await page.getByRole("button",{name:"Next transfer"}).click();
    assert.match(await page.locator(".sample").innerText(),/2 SOL/);
    await page.getByRole("button",{name:"Previous transfer"}).click();
    assert.equal(await nodes.nth(0).getAttribute("aria-pressed"),"true");
  }
  await nodes.nth(3).click();
  await page.getByRole("button",{name:/Also received/}).click();
  assert.equal(await page.locator("select").inputValue(),"1");
  assert.equal(await nodes.nth(3).getAttribute("aria-pressed"),"true");
  assert.equal(await page.locator(".sample a[href*='/tx/']").first().getAttribute("href"),"https://solscan.io/tx/"+tx(65).signature);
  assert.equal(await page.locator(".sample a[href*='/tx/']").last().getAttribute("href"),"https://solscan.io/tx/"+tx(8).signature);
  await page.locator("select").selectOption("0");
  assert.equal(await nodes.first().getAttribute("aria-pressed"),"true");
  for(const n of [1,2]){
    const small=sample();
    small.history.replay={...replay,currency:"USDC",quote_decimals:6};
    small.links.groups=[small.links.groups[0]];
    const g=small.links.groups[0];
    g.recipients=n;
    g.wallets=g.wallets.slice(0,n);
    g.transfers=g.transfers.slice(0,n).map(t=>({...t,deposit_lamports:null}));
    await draw(small);
    assert.equal(await nodes.count(),n);
    await nodes.last().click();
    assert.match(await page.locator(".sample").innerText(),/1,000 USDC/);
    assert.doesNotMatch(await page.locator(".sample").innerText(),/Total deposited/);
  }
  const partial=sample();
  partial.history.status="partial";
  partial.history.replay={...replay,status:"partial",outcome:"refundable",first_refund:tx(81),refunds_observed:3,claims_observed:0};
  await draw(partial);
  assert.equal(await nodes.count(),0);
  assert.match(await details.innerText(),/Partial history/);
  assert.match(await details.innerText(),/3 refunds observed/);
  assert.doesNotMatch(await details.innerText(),/Accepted before fees|First deposit|hard cap|excess/i);
  const malformed=sample();
  malformed.links.groups[0].source="<svg onload=alert(1)>";
  malformed.links.groups[1].transfers.forEach(t=>t.signature="javascript:alert(1)");
  malformed.history.capacity_rule="stop_at_hard_cap";
  malformed.history.replay={...replay,first_claim:{signature:"/<img>"},first_credit:{signature:"javascript:foo"}};
  await draw(malformed);
  assert.equal(await nodes.count(),0);
  assert.equal(await page.locator("img").count(),0);
  assert.match(await details.innerText(),/Full/);
  assert.doesNotMatch(await details.innerText(),/Pro rata|First observed claim/);
  assert.ok((await page.locator("a").evaluateAll(as=>as.map(a=>a.href))).every(url=>/^https:\/\/solscan\.io\/tx\/[A-Za-z0-9]+$/.test(url)));
  await draw({...sample(),cluster:"devnet"});
  assert.equal(await page.locator("a").count(),0);
  await page.evaluate(()=>window.retire());
  assert.equal(await page.locator("main > *").count(),0);
  assert.deepEqual(errors,[]);
  assert.deepEqual(unexpected,[]);
  console.log("Launch graph and timeline · 125 recipients, 6 widths, keyboard, evidence links, partial replay and invalid data passed");
}finally{
  await browser.close();
}
