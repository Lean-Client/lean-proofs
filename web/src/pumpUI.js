// Pump.fun is a deferred mint and a single curve purchase. No pool, team,
// protocol, existing token or custom quote parameters cross this boundary.
import { MIN_SOL, MAX_DELAY, MAX_LEN, MIN_WINDOW } from "./launch.js";
import { PUMP, pumpQuote } from "./pump.js";
import { walletPolicy, walletLabel } from "./walletCapUI.js";
import { projectProblem, hasProject } from "./projectForm.js";
import { poolMark } from "./poolMarks.js";

const bytes = s => new TextEncoder().encode(s).length;
const clean = s => /^[\x20-\x7e]+$/.test(s);
export const pumpSteps = ["Token", "Sale terms", "Curve buy", "Review"];
export const pumpDefaults = params => ({
  soft: params.maxGross < 1_000_000_000n ? params.maxGross : 1_000_000_000n,
  hard: params.maxGross,
});

export function pumpPlan(w, {quoteInput, now, release, wallet, fmt}) {
  const {name,symbol,uri} = Object.fromEntries(["name","symbol","uri"].map(key=>[key,w.tm[key].trim()]));
  const P = Array.from({length:8},()=>[]);
  const params = w.pumpParams;
  if (!name || !clean(name) || bytes(name)>32) P[0].push("Use 1 to 32 printable ASCII characters for the token name.");
  if (!symbol || !clean(symbol) || /[\s"\\/]/u.test(symbol) || bytes(symbol)>10)
    P[0].push("Use a symbol of 1 to 10 printable ASCII characters without spaces, quotes or slashes.");
  const issue = projectProblem(w.newProject,uri);
  if (issue) P[0].push(issue);
  else if (!uri && !hasProject(w.newProject))
    P[0].push("Add artwork, a description, a project link or a hosted metadata file.");
  else if (uri && (bytes(uri)>179 || !clean(uri) || !/^(https|ipfs):\/\//.test(uri)))
    P[0].push("Use an HTTPS or IPFS metadata address up to 179 bytes.");

  const soft = quoteInput(w.soft,9), hard = quoteInput(w.hard,9);
  const capPolicy = walletPolicy(w,soft,true), {limited,bps:walletCapBps} = capPolicy;
  const walletCap = capPolicy.mode==="dynamic" ? capPolicy.opening : limited ? quoteInput(w.walletCap,9) : 0n;
  if (!soft || !hard || soft<MIN_SOL) P[3].push("Enter both caps in SOL with up to nine decimals. The minimum raise is 0.01 SOL.");
  else if (soft>hard) P[3].push("The soft cap cannot exceed the hard cap.");
  else if (params && hard>params.maxGross) P[3].push("The maximum raise at this curve quote is "+fmt(params.maxGross,9)+" SOL, including fees.");
  if (capPolicy.mode==="dynamic" && (!walletCapBps || (soft && !walletCap)))
    P[3].push("Enter a wallet share from 0.01% to 100% with up to two decimal places.");
  else if (capPolicy.mode==="fixed" && limited && (!walletCap || walletCap<MIN_SOL || (hard && walletCap>hard)))
    P[3].push("Use a wallet limit of at least 0.01 SOL and at most the hard cap.");

  const immediate = w.immediate;
  const start = immediate ? 0 : Date.parse(w.start)/1000;
  const hours = /^\d+(?:\.\d{1,6})?$/.test(w.instantHours) ? Number(w.instantHours) : 0;
  const end = immediate ? Math.round(hours*3600) : Date.parse(w.end)/1000;
  if (!immediate && (!Number.isSafeInteger(start) || start<now+120 || start>now+Number(MAX_DELAY)))
    P[5].push("Choose an opening two minutes to 30 days from now.");
  if (!Number.isSafeInteger(end) || end-start<Number(MIN_WINDOW) || end-start>Number(MAX_LEN))
    P[5].push("Allow 24 hours to 30 days for contributions.");
  if (!release || w.venue!==PUMP || w.quote!==0 || ![0,1].includes(w.fill) || w.customQuote || w.mint || w.tm.mode!=="new" || w.handover)
    P[4].push("This Pump.fun release is unavailable for these terms.");
  else if (!params) P[4].push(w.pumpError || "Reading Pump.fun curve and fees…");
  let low,high;
  if (params && !P[3].length) {
    try { low=pumpQuote(params,soft); high=pumpQuote(params,hard); }
    catch { P[4].push("Cannot quote this range. Refresh the curve and check both caps."); }
  }
  if (!wallet) P[7].push("Connect your wallet.");
  const S = [P[0], [...P[3],...P[5]], P[4], P[7]];
  const terms={name,symbol,uri,soft,hard,start,end,walletCap:walletCapBps?0n:walletCap,walletBps:walletCapBps,fill:w.fill};
  return {pump:true,P,S,params,low,high,terms,soft,hard,immediate,start,end,capPolicy,limited,walletCap,walletCapBps,
    dynamicReady:true,capReady:true,scheduled:true,release,qd:9,warn:[],ok:S.every(issues=>!issues.length)};
}

export const pumpMark = size => `<img src="${poolMark[PUMP]}" width="${size}" height="${size}" alt="">`;

export function pumpChoice(selected) {
  return `<div class="pf-choice" role="group" aria-label="Trading venue">
    <button type="button" data-pool-route aria-pressed="${!selected}">
      <img src="/logo.svg" width="26" height="26" alt=""><span><b>Liquidity pool</b><small>New or existing token</small></span></button>
    <button type="button" data-venue="${PUMP}" aria-pressed="${selected}">
      ${pumpMark(26)}<span><b>Pump.fun</b><small>New token at launch</small></span></button>
  </div>`;
}

export function pumpCeiling(w,fmt) {
  const p=w.pumpParams;
  return `<div class="pf-limit">
    <div role="status">${p?`<b>${fmt(p.maxGross,9)} SOL maximum</b><small>Estimated full curve purchase, including Lean and Pump.fun fees.</small>`:
      w.pumpError?"Curve quote unavailable. Retry before announcing.":"Reading Pump.fun curve and fees…"}</div>
    ${p?`<button type="button" class="linkbtn" id="pfMax">Use maximum</button>`:""}
    <button type="button" class="linkbtn" id="pfRefresh" ${w.pumpLoading?"disabled":""}>${w.pumpLoading?"Loading…":"Refresh"}</button>
  </div>`;
}

export function pumpTable(pl,fmt) {
  if (!pl.low || !pl.high) return '<p class="note">Check both caps and the curve quote in Sale terms to see the purchase.</p>';
  const sol=n=>fmt(n,9)+" SOL";
  const coins=n=>fmt(n,6);
  const row=(label,show)=>`<div role="row"><span role="rowheader">${label}</span><b role="cell">${show(pl.low)}</b><b role="cell">${show(pl.high)}</b></div>`;
  const average=q=>(Number(q.accepted)/Number(q.tokens)/1000).toLocaleString("en-US",{maximumSignificantDigits:4})+" SOL";
  return `<div class="pf-table" role="table" aria-label="Estimated curve purchase at both caps">
    <div role="row"><span role="columnheader">Estimate</span><b role="columnheader">Soft cap</b><b role="columnheader">Hard cap</b></div>
    ${row("Accepted",q=>sol(q.accepted))}
    ${row("Lean fee · 5%",q=>sol(q.fee))}
    ${row("Buy budget",q=>sol(q.net))}
    ${row("Pump.fun fee",q=>sol(q.protocolFee))}
    ${row("Creator fee",q=>sol(q.creatorFee))}
    ${row("To the curve",q=>sol(q.curveSol))}
    ${row("Average per token",average)}
    ${row("Tokens shared",q=>coins(q.tokens))}
  </div>
  <p class="note">The Pump.fun fee includes an extra charge for buying in the same slot as token creation${pl.params.taxBps!=null?" ("+Number(pl.params.taxBps)/100+"%)":""}. Pump.fun sets the supply. Creator fees go to the launcher under Pump.fun’s rules. The amounts shown are estimates.</p>`;
}

export function pumpSummary(w,pl,{fmt,esc,avatar,date,days}) {
  const nm={...w.tm,uri:w.newProject.checked?.uri===w.tm.uri.trim()?w.tm.uri.trim():""};
  return `<div class="w-progress"><b>Pump.fun preview</b>${pumpMark(24)}</div>
    <div class="wtok">${avatar(nm,nm.symbol||"preview",false,null,w.newProject.image)}
      <div><b>${esc(nm.name||"Your token")}</b><small>${esc(nm.symbol||"Symbol")}</small></div></div>
    <section id="prSummary" class="project-details" hidden></section>
    <div class="facts">
      <div><span>Raise</span><b class="num">${pl.soft&&pl.hard?fmt(pl.soft,9)+" – "+fmt(pl.hard,9)+" SOL":"–"}</b></div>
      <div><span>Per wallet</span><b>${walletLabel(pl,"SOL",fmt)}</b></div>
      <div><span>Opens</span><b>${pl.immediate?"Immediately":pl.start?date(pl.start):"–"}</b></div>
      <div><span>${pl.immediate?"Duration":"Closes"}</span><b>${pl.end?pl.immediate?days(pl.end):date(pl.end):"–"}</b></div>
      <div><span>Lean fee</span><b>5% of accepted SOL</b></div>
      <div><span>Buy at hard cap</span><b>${pl.high?fmt(pl.high.net,9)+" SOL":"–"}</b></div>
    </div>
    ${pl.high?pumpMeter(pl.params,pl.high.tokens,fmt,"Estimated purchase at the hard cap"):""}
    ${w.step!==1?'<button id="wPriceJump" type="button" class="ec-jump">Edit SOL caps →</button>':""}
    <p class="note">Announce the sale first. Anyone can settle after a successful raise. That transaction creates the token and buys on the new curve.</p>`;
}

export function pumpMeter(params,tokens,fmt,label) {
  const pct=Number(tokens*10000n/params.realTokens)/100;
  return `<div class="pf-meter">
    <span>${label}</span><strong>${fmt(tokens,6)} tokens</strong>
    <progress aria-label="Share of curve inventory" value="${pct}" max="100"></progress>
    <small>${pct}% of ${fmt(params.realTokens,6)} tokens on the initial curve</small>
  </div>`;
}
