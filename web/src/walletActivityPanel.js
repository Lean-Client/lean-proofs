// Optional read-only evidence for one launch. No connected-wallet state,
// signing helpers or transaction decisions belong in this component.
import {isKey,b58decode} from "./market.js";
import {formatInterval} from "./fairness.js";

const mainnet="mainnet-beta",freshMs=180000;
const count=n=>Number.isSafeInteger(n)&&n>=0;
const bps=n=>count(n)&&n<=10000;
const address=a=>typeof a==="string"&&a.length<=44&&isKey(a);
const signature=s=>typeof s==="string"&&/^[1-9A-HJ-NP-Za-km-z]{64,88}$/.test(s)&&b58decode(s).length===64;
// Integer basis points truncate. A zero reading can hide a tiny share.
const percent=(n,zero=false)=>!bps(n)?"Unknown":n===0&&!zero?"&lt;0.01%":(n/100)+"%";
const clock=t=>new Date(t).toISOString().slice(0,19).replace("T"," ")+" UTC";
const requireData=ok=>{if(!ok)throw Error("Unconfirmed launch activity");};
const metric=(label,value)=>`<div><dt>${label}</dt><dd>${value}</dd></div>`;
function txLink(sig,label){
  requireData(signature(sig));
  return `<a target="_blank" rel="noopener noreferrer" href="https://solscan.io/tx/${sig}">${label} ↗</a>`;
}

function sol(amount) {
  requireData(typeof amount==="string"&&/^[1-9]\d{0,19}$/.test(amount));
  const str=amount.padStart(10,"0");
  return str.slice(0,-9)+("."+str.slice(-9)).replace(/\.?0+$/,"")+" SOL";
}

function fundingGroup(g,r,acct,full,total) {
  requireData(g && address(g.source) && ["creator","participant","shared"].includes(g.kind) &&
    (g.kind!=="creator"||g.source===r.l.launcher) && Array.isArray(g.wallets) &&
    g.wallets.length>0 && g.wallets.length<=100 && g.wallets.every(a=>address(a)&&a!==g.source) &&
    new Set(g.wallets).size===g.wallets.length && Array.isArray(g.transfers)&&g.transfers.length);
  const recipients=g.recipients??g.wallets.length;
  requireData(count(recipients)&&recipients>=g.wallets.length&&recipients<=total);
  const who=g.kind==="creator"?"Creator":g.kind==="participant"?"Contributor":"Shared source";
  const txs=g.transfers.slice(0,12).map(t=>{
    requireData(t && t.from===g.source && g.wallets.includes(t.to));
    const deposits=full&&t.deposit_lamports!=null?`<span>Deposited ${sol(t.deposit_lamports)}</span>`:"";
    return `<li>${acct(t.to,mainnet)} <span>Received ${txLink(t.signature,sol(t.lamports))}</span> ${deposits}</li>`;
  });
  return `<details class="lv-source lv-funding">
    <summary>${who} → ${recipients} wallet${recipients===1?"":"s"}${full&&bps(g.combined_bps)?" · "+percent(g.combined_bps)+" of deposits":""}</summary>
    <p>From ${acct(g.source,mainnet)} before each recipient’s first deposit. Largest observed transfer per recipient. Shares count recipients only.</p>
    ${txs.length<recipients?`<p>Showing ${txs.length} example transfers for ${recipients} recipients.</p>`:""}
    ${g.batch_transfers===true?"<p>One transaction sent SOL to multiple recipients.</p>":""}
    <ul aria-label="Sample transfers from this source">${txs.join("")}</ul>
    </details>`;
}

function historySummary(h,firstCome,acct) {
  const first=Date.parse(h.first_deposit_at);
  if(h.status!=="reconciled")return `<p>${h.status==="pending"?"Check again after contributions begin.":"Deposit shares and timing are unknown until the history matches the on-chain total."}</p>`;
  const rows=Array.isArray(h.largest)?h.largest.slice(0,10).map(row=>{
    requireData(address(row?.wallet)&&bps(row.bps));
    const proof=row.first?.signature?txLink(row.first.signature,"First deposit"):"";
    return `<li>${acct(row.wallet,mainnet)} ${proof} <b>${percent(row.bps)}</b></li>`;
  }).join(""):"";
  return `<dl class="lv-stat">
      ${metric("Contributors",h.wallets+" wallet"+(h.wallets===1?"":"s"))}
      ${metric("First 5 min",percent(h.first_5m_bps))}
      ${metric("Creator wallet",percent(h.creator_bps))}
      ${metric("Top wallet",percent(h.top_1_bps))}
      ${metric("Top 5 wallets",percent(h.top_5_bps))}
      ${metric("Top 10 wallets",percent(h.top_10_bps))}
    </dl>
    <p>Shares of credited deposits before refunds. Transfers and claims can change what people hold.</p>
    ${rows?`<details class="lv-source"><summary>Largest contributors</summary><ul>${rows}</ul></details>`:""}
    ${Number.isFinite(first)?`<p>First deposit · ${h.first_credit?.signature?txLink(h.first_credit.signature,clock(first)):clock(first)}</p>`:""}
    ${firstCome?`<p>Time to fill · ${count(h.fill_seconds)?"≈ "+formatInterval(h.fill_seconds):"Unconfirmed"}</p>`:
      "<p>Reaching the cap does not end a pro rata sale.</p>"}`;
}

function holderBreakdown(holders,acct) {
  const roles=new Map([["launch_escrow","Launch escrow"],["pool_vault","Pool vault"],["creator","Creator"]]);
  const rows=Array.isArray(holders.owners)?holders.owners.slice(0,10).map(row=>{
    requireData(address(row?.owner)&&Array.isArray(row.roles)&&bps(row.bps));
    const label=row.roles.map(k=>roles.get(k)).filter(Boolean).join(" · ");
    return `<li>${acct(row.owner,mainnet)} <span>${label||"Unclassified"}</span> <b>${percent(row.bps)}</b></li>`;
  }).join(""):"";
  return `<p>${holders.accounts} token account${holders.accounts===1?"":"s"} sampled at slot ${holders.slot}. The largest observed owner address holds ${percent(holders.largest_owner_bps)} of supply in this sample.</p>
    <p>A vault can hold for others. One person can use many addresses. Balances alone do not establish what anyone can sell.</p>
    ${rows?`<details class="lv-source"><summary>Owner addresses and shares</summary><ul>${rows}</ul></details>`:""}`;
}

function issuanceSummary(issue){
  if(!issue||issue.status==="curve")return "";
  if(!["matched","mismatch"].includes(issue.status))return "<p>Issuance history could not be confirmed through the announcement.</p>";
  const n=issue.decimals;
  requireData(count(n)&&n<=255);
  const units=text=>{
    requireData(typeof text==="string"&&/^\d{1,24}$/.test(text));
    const v=text.padStart(n+1,"0");
    return (n?v.slice(0,-n):v).replace(/\B(?=(\d{3})+(?!\d))/g,",")+(n?("."+v.slice(-n)).replace(/\.?0+$/,""):"");
  };
  const rows=[["Before announcement transaction",issue.before_announcement_tx],
    ["Minted through announcement",issue.minted],["Burned through announcement",issue.burned],
    ["In escrow after announcement",issue.escrow_after_announcement_tx],["Announced allocation",issue.allocated]];
  const matched=issue.status==="matched";
  return `<details class="lv-source"${matched?"":" open"}>
    <summary>${matched?"Issuance and launch escrow matched":"Issuance or escrow differed from the announced amount"}</summary>
    <p>${issue.before_announcement_tx==="0"?"No earlier outstanding supply was observed.":"Tokens existed before the announcement transaction."} Earlier minting can be part of launch setup.</p>
    <ul>${rows.map(([name,value])=>`<li>${name} <b>${units(value)}</b></li>`).join("")}</ul>
    <p>${txLink(issue.initialized?.signature,"Mint initialized")} · ${txLink(issue.announcement?.signature,"Escrow at announcement")}</p>
    <p>Standard mint and burn instructions in up to 80 indexed transactions. This does not establish who had prior trading access or who controls the tokens today.</p>
  </details>`;
}

function allocationSummary(d) {
  if(d?.basis!=="announced_base_units")return "";
  const delta=typeof d.supply_change==="string" && /^-?\d{1,20}$/.test(d.supply_change)?BigInt(d.supply_change):null;
  return `<p>Announced allocations · Team ${percent(d.team_bps,d.team==="0")} · Protocol ${percent(d.protocol_bps,d.protocol==="0")}</p>
    ${delta==null?"":`<p>Current supply is ${delta===0n?"equal to":delta>0n?"above":"below"} the announced allocation. This comparison cannot identify every mint or burn.</p>`}`;
}

export function activityReport(report,r,acct,now=Date.now()){
  const {history:h,links,holders,slot,observed_at}=report;
  const observed=Date.parse(observed_at);
  requireData(report.read_only===true && report.cluster===mainnet && r.cluster===mainnet &&
    address(r.address) && report.presale===r.address && address(r.l.mint) && report.mint===r.l.mint &&
    address(r.l.launcher) && report.launcher===r.l.launcher && address(r.program) && report.program===r.program &&
    count(slot) && slot>0 && typeof observed_at==="string" && observed<=now+15000 && now-observed<=freshMs &&
    ["pending","unknown","partial","reconciled"].includes(h?.status) && count(h.wallets) &&
    Array.isArray(links?.groups)&&count(links.wallets_checked)&&count(links.wallets_total)&&links.wallets_checked<=links.wallets_total);
  const full=h.status==="reconciled";
  const heading=full?"Reconciled deposits":h.status==="pending"?"Deposits pending":
    h.status==="partial"?"Partial deposit history":"Deposit history unavailable";
  const groups=links.groups.slice(0,6);
  const senders=links.sources_checked??0;
  requireData(count(senders));
  const funding=links.wallets_checked||senders?
    `<p>Sampled incoming SOL transfers for ${links.wallets_checked} of ${links.wallets_total} contributors.
      ${senders?`Also compared recent transactions from ${senders} sender${senders===1?"":"s"} against all contributors.`:""}
      ${links.complete===true?"":"Coverage is partial."}</p>
    <p class="lv-snapshot">Direct transfers ≥0.01 SOL in the 24h before each first deposit. Up to 12 early or large contributors, 25 transactions per wallet${senders?" and 80 per sender":""}. Indirect and token transfers are outside this check.</p>
    ${groups.length?`<p>A small transfer may only cover fees. A sender may be an exchange. Transfers alone cannot establish who controls these wallets. Groups may overlap.</p>
    ${groups.map(g=>fundingGroup(g,r,acct,full,links.wallets_total)).join("")}
    ${count(links.group_count)&&groups.length<links.group_count?`<p>Showing ${groups.length} of ${links.group_count} funding groups.</p>`:""}`:
      "<p>No shared sources identified in this sample. Other links may exist.</p>"}`:
    "<p>No funding history checked. Wallet relationships are unknown.</p>";
  const sampled=holders?.status==="sample"&&holders.mint===r.l.mint&&count(holders.slot)&&
    count(holders.accounts)&&holders.accounts>0&&bps(holders.largest_owner_bps);
  const balances=sampled?holderBreakdown(holders,acct):
    holders?.status==="pending"?"The mint is pending. Check balances after settlement.":"Holder concentration could not be confirmed.";
  // Build paths locally. Never put a provider-supplied URL into the page.
  const map="https://v2.bubblemaps.io/map?address="+r.l.mint+"&chain=solana";
  return `<p class="lv-snapshot">Activity snapshot · slot ${slot} · ${clock(observed)}</p>
    <h4>${heading}</h4>${historySummary(h,r.l.terms.fill===1,acct)}
    <h4>Funding links</h4>${funding}
    <h4>Supply at launch and today</h4>
    ${issuanceSummary(report.issuance)}
    ${sampled?balances:`<p>${balances}</p>`}
    ${allocationSummary(report.distribution)}
    ${holders?.status==="pending"?"":`<p class="lv-external">
      ${report.maps?.bubblemaps===map?`<a href="${map.replace("&","&amp;")}" target="_blank" rel="noopener noreferrer">Bubblemaps ↗</a>`:""}
      <a href="https://app.insightx.network/atlas?network=sol" target="_blank" rel="noopener noreferrer">InsightX Atlas ↗</a>
      <button type="button" class="linkbtn" data-copy="mintId">Copy mint</button>
    </p>`}`;
}

export const activityDisclosure=`<details id="lvActivity">
  <summary>Wallet activity and early deposits</summary>
  <div data-activity-body></div>
  <p role="status"></p>
  <button type="button" class="linkbtn" hidden>Refresh activity</button>
</details>`;

export function wireLaunchActivity(root,r,acct){
  const section=root.querySelector("#lvActivity");
  if(!section || r.cluster!==mainnet || !address(r.address))return;
  const body=section.querySelector("[data-activity-body]"), status=section.querySelector('[role="status"]');
  const refresh=section.querySelector("button");
  let request,expiry;
  async function load(){
    if(!section.open||!section.isConnected||request)return;
    clearTimeout(expiry);
    const controller=new AbortController();
    request=controller;
    const timeout=setTimeout(()=>controller.abort(),30000);
    status.textContent="Checking public deposits and wallet links…";
    refresh.disabled=true;
    body.replaceChildren();
    try{
      const response=await fetch("/api/launch-activity?presale="+r.address,{
        credentials:"omit",referrerPolicy:"no-referrer",cache:"no-store",redirect:"error",signal:controller.signal
      });
      requireData(response.ok);
      const report=await response.json();
      if(request!==controller||!section.isConnected)return;
      body.innerHTML=activityReport(report,r,acct);
      status.textContent="";
      expiry=setTimeout(()=>{
        if(section.isConnected)status.textContent="Activity snapshot may be out of date. Refresh to check again.";
      },Math.max(0,Date.parse(report.observed_at)+freshMs-Date.now()));
    }catch{
      if(request===controller && section.isConnected)status.textContent="Couldn’t confirm this sale’s activity. Wallet links and timing remain unknown.";
    }finally{
      clearTimeout(timeout);
      if(request===controller){
        request=null;
        refresh.hidden=false;
        refresh.disabled=false;
      }
    }
  }
  section.ontoggle=()=>{
    if(section.open){if(!body.childElementCount)void load();}
    else if(request){request.abort();request=null;}
  };
  refresh.onclick=load;
}
