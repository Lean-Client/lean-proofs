// The simulator is read-only for announced sales. Only the wizard can copy
// an exact selected amount to a draft, through an explicit button click.
import { quoteLabel } from "./raiseToken.js";
import { valuationText, rateNote, fxToken } from "./launchUsd.js";
import { presaleEconomics, poolCurve, formatRatio } from "./presaleEconomics.js";

const MAX=(1n<<64n)-1n;
const pct=(amount,total)=>formatRatio([amount*100n,total],4)+"%";
const ratio=(n,d)=>Number(n*1000000n/d)/1000000;
const precise=(n,unit,digits=6)=>formatRatio([n,unit],digits);
const whole=(n,unit)=>{
  const fraction=(n%unit).toString().padStart(unit.toString().length-1,"0").replace(/0+$/,"");
  return (n/unit).toLocaleString("en-US")+(fraction?"."+fraction:"");
};
function chart(kind,points,x,y,marker,guide="") {
  const dots=points.map(p=>`${x(p)},${y(p)}`).join(" ");
  const fill=kind+"Fill", cx=x(marker), cy=y(marker);
  return `<svg viewBox="0 0 600 120" preserveAspectRatio="none" aria-hidden="true">
    <defs><linearGradient id="${fill}" x2="0" y2="1"><stop stop-color="currentColor" stop-opacity=".2"/><stop offset="1" stop-color="currentColor" stop-opacity=".02"/></linearGradient></defs>
    <path d="M0 8H600 M0 44H600 M0 80H600 M0 116H600" stroke="var(--paper-3)" fill="none"/>
    ${guide}
    <polygon points="${x(points[0])},116 ${dots} ${x(points.at(-1))},116" fill="url(#${fill})"/>
    <polyline points="${dots}" fill="none" stroke="currentColor" stroke-width="2.8" vector-effect="non-scaling-stroke"/>
    <path d="M${cx} ${cy} V116" stroke="currentColor" stroke-dasharray="4 3" stroke-width="1.5" vector-effect="non-scaling-stroke"/>
    </svg><i class="ec-dot" style="left:${cx/6}%;top:${cy/1.2}%"></i>`;
}
const item=(label,value)=>`<div><span>${label}</span><strong>${value}</strong></div>`;
function priceGap({price,poolPrice}) {
  if (!price || !poolPrice) return "";
  const sale=price[0]*poolPrice[1], pool=poolPrice[0]*price[1];
  if (sale===pool) return "Matches sale price";
  const less=pool<sale, diff=less?sale-pool:pool-sale;
  if (diff*10000n<sale) return "Within 0.01% of sale price";
  const gap=less && diff*10000n>sale*9999n ? "Over 99.99%" : pct(diff,sale);
  return gap+(less ? " below" : " above")+" sale price";
}
const saved=new Map();
export function clearScenario(key){saved.delete(key);}
export function presaleView(input,{key="draft",example=false,prospective=false,focusPool=false,scheduled=input?.scheduled,onCap=null,now}={}) {
  const model=presaleEconomics(input,{now});
  if (!model) return null;
  const m=model, q=quoteLabel(input), fx=fxToken(input,q), low=m.soft.used, high=m.hard.used;
  const upper=m.fill?high:high>MAX*4n/5n?MAX:high*5n/4n;
  const money=(n,sig=7)=>precise(n,m.quoteUnit,sig)+" "+q;
  const price=p=>formatRatio(p,6)+" "+q;
  const value=pair=>valuationText(fx,input.cluster,pair);
  const exactMoney=n=>whole(n,m.quoteUnit)+" "+q;
  const wallets=n=>n.toLocaleString("en-US")+(n===1n?" wallet":" wallets");
  const capped=m.walletCap>0n;
  const compare=m.customSplit || m.tax || m.quoteInfo?.transferFee || m.virtualA || m.virtualB || m.binStep;
  const editable=input.state == null && !example && typeof onCap==="function";
  const tokens=n=>precise(n,m.tokenUnit,11);
  const walletTokens=n=>{
    const label=tokens(n);
    return label===whole(n,m.tokenUnit)?label:"≈ "+label;
  };
  const caps=(id,label,p)=>`<button type="button" data-ec-choose="${id}" class="ec-cap">
    <span>${label}</span><strong>${whole(p.used,m.quoteUnit)} ${q}</strong>
    <span>${compare?"Sale price":"Price per token"}</span>
    <b>${price(p.price)}</b>
    <span class="ec-fdv">${compare?"Sale FDV":"Starting market cap"}¹</span>
    <b>${value(p.fdv)}</b>
    ${compare?`<span class="ec-fdv">Est. pool price</span>
    <b>${p.poolPrice?price(p.poolPrice):"—"}</b>
    <span>${priceGap(p)}</span>
    <span class="ec-fdv">Est. pool FDV¹</span>
    <b>${value(p.poolFdv)}</b>`:""}
    ${capped?`<small class="ec-count">At least ${wallets(p.minWallets)}</small>`:""}</button>`;
  const active=["open","filled","finalize","claim"].includes(m.phase) && m.current.raised>0n;
  const defaultKey=active?"actual":"soft";
  const labels={soft:"Soft cap",hard:"Hard cap",actual:m.phase==="claim"?"Final raise":"Raised so far"};
  const s=saved.get(key)||{choice:defaultKey,pool:10,open:false,value:0};
  if (focusPool && !s.focusPool) s.open=true;
  s.focusPool=focusPool;
  if (!active && s.choice==="actual") s.choice="soft";
  if(saved.size>20 && !saved.has(key))saved.delete(saved.keys().next().value);
  saved.set(key,s);
  const allocation=[[m.tPresale,"For sale"],[m.tPool,"Pool liquidity"],[m.tTeam,"Team"],[m.tProtocol,"Protocol"]].filter(([n])=>n);
  const body=`<section class="ec" id="pricePreview" aria-label="Supply and price calculator">
    <div class="ec-title"><h3>Supply &amp; price</h3><span>${example?"Example caps":m.phase==="draft"?"Fair Launch preview":"What if"}</span></div>
    ${example?`<p>Explore a sample raise before you set your caps. These values are only a preview.</p>`:""}
    ${["refund","reclaimed"].includes(m.phase)?'<p class="ec-ended">This sale did not launch. These figures only model its announced terms.</p>':""}
    <div class="ec-offer"><strong title="${whole(m.tPresale,m.tokenUnit)}">${tokens(m.tPresale)} tokens</strong> for sale · ${pct(m.tPresale,m.supply)} of ${m.tax?"deposited tokens":"supply"}</div>
    <div class="ec-bar" aria-hidden="true">${allocation.map(([n])=>`<i style="flex:${ratio(n,m.supply)}"></i>`).join("")}</div>
    <div class="ec-legend">${allocation.map(([n,label])=>`<span title="${whole(n,m.tokenUnit)} tokens"><i></i>${label} ${pct(n,m.supply)}</span>`).join("")}</div>
    <p>${prospective?"This uses the token settings from step 1. ":""}${m.customSplit?`Contributors split the tokens for sale in proportion to their deposits. The pool gets ${pct(m.poolBps,10000n)} of the accepted raise and ${tokens(m.tPool)} allocated tokens${m.tax || m.quoteInfo?.transferFee ? " before issuer fees" : ""}. For the same raise, fewer pool tokens mean a higher opening price and more mean a lower one.`:"Contributors share a fixed allocation. A bigger raise means a higher price per token, up to the hard cap."}</p>
    <div class="ec-rules">
      <div><span>Launch fee</span><strong>5% of accepted ${q}</strong></div>
      <div><span>Wallet cap</span><strong>${m.walletCapBps ? m.walletCapBps / 100 + "% dynamic" : capped?exactMoney(m.walletCap):"No limit"}</strong></div>
      <p>${m.tax ? "Lean takes no launch tokens." : "No launch tokens go to fees."} Pool tokens provide liquidity.${m.tax || m.quoteInfo?.transferFee ? " Estimates use today’s tax. Actual settlement and claim amounts can differ when rates change." : ""}${capped?" Deposits from the same wallet count together before refunds.":""}</p>
    </div>
    <div class="ec-pick">Compare the two caps <span>Pick one to model the raise</span></div>
    <div class="ec-caps">${caps("soft","Soft cap",m.soft)}${caps("hard","Hard cap",m.hard)}</div>
    <p class="ec-small">¹ ${compare?"Fully diluted value (FDV) uses each price ×":"Sale price ×"} ${m.tax || m.mintCanExpand ? "current or planned" : m.phase==="draft"?"planned":"announced"} supply, including pool and reserved tokens. Circulating market cap may differ.${m.virtualA || m.virtualB ? " The pool price includes virtual reserves." : ""}${m.binStep?" The pool price uses the starting DLMM bin.":""}${m.damm && m.customSplit?" The DAMM estimate assumes the default position at settlement.":""}${m.tax?" Sale price uses allocations before claim taxes. The pool price uses tokens received after tax.":""}${rateNote(fx,input.cluster)}${m.mintCanExpand?" The mint authority can issue additional tokens.":""}</p>
    <div class="ec-stage">
      <div class="ec-chart-head"><b>Price simulator</b><span>Move the slider to change the total</span></div>
      <div class="ec-title"><label for="ecRange">${m.fill?"Accepted":"Contributed"}</label>
        <output for="ecRange" id="ecRaise"></output></div>
      <div class="ec-plot" id="ecPlot"></div>
      <input type="range" id="ecRange" min="0" max="1000" step="1" aria-label="Explore total contributions" aria-describedby="ecStatus">
      <div class="ec-ticks"><span>0 ${q}</span><span>${money(upper)}</span></div>
      <div class="ec-snap">${(active?["soft","actual","hard"]:["soft","hard"]).map(k=>`<button type="button" data-ec-choose="${k}">${labels[k]}</button>`).join("")}</div>
      ${editable ? `<div class="ec-apply" role="group" aria-label="Apply the simulated amount to your draft">
        <button type="button" id="ecSoft">Set as soft cap</button>
        <button type="button" id="ecHard">Set as hard cap</button>
      </div>` : ""}
      <div class="ec-data" id="ecValues" aria-live="polite" aria-atomic="true"></div>
      <p id="ecStatus"></p>
    </div>
    <details class="ec-more" id="ecAfter"${s.open?" open":""}>
      <summary>Explore trading after launch</summary>
      <div id="ecPoolOpen"></div>
      <div id="ecPoolSimulator" hidden>
        <div class="ec-title"><label for="ecBuy">Example buy</label><output id="ecPay" for="ecBuy"></output></div>
        <div class="ec-plot ec-pool-plot" id="ecPoolPlot"></div>
        <input type="range" id="ecBuy" min="0" value="${s.pool}" max="100" aria-label="Example buy after the pool opens">
        <div class="ec-data" id="ecQuote" aria-live="polite"></div>
        <p>Each point shows one purchase from the opening pool. This constant product example excludes trading fees, deposit rounding and later trades.</p>
      </div>
    </details>
    <p class="ec-small">${example?'Enter your own caps above to replace this example. ':''}Figures assume the pool opens by the deadline. The fee rounds down to whole ${m.quote?q+" base units":"lamports"}. Token claims and excess refunds round down per receipt.</p>
  </section>`;
  function bind(root) {
    if (!root) return;
    const el=id=>root.querySelector("#"+id);
    const range=el("ecRange"), buy=el("ecBuy"), after=el("ecAfter");
    let curve;
    function paintPool() {
      if (!curve?.supported) return;
      const ps=curve.points;
      buy.max=ps.length-1;
      const p=ps[Math.min(s.pool,ps.length-1)];
      buy.value=ps.indexOf(p);
      const label=money(p.quoteIn);
      el("ecPay").textContent=label;
      buy.setAttribute("aria-valuetext",label);
      const [n,d]=ps.at(-1).price;
      el("ecPoolPlot").innerHTML=chart("pool",ps,a=>600*ratio(a.quoteIn,ps.at(-1).quoteIn),
        a=>116-108*ratio(a.price[0]*d,a.price[1]*n),p);
      const fdv=[p.price[0]*m.valuationSupply,p.price[1]*m.tokenUnit];
      el("ecQuote").innerHTML=item("Tokens out",tokens(p.tokensOut))+item("Price after buy",price(p.price))+
        item("Market cap after¹",value(fdv))+item("Average price",p.averagePrice?price(p.averagePrice):"—");
    }
    let scale = upper;
    function paint(personalDemand) {
      const demand=personalDemand ?? (s.choice==="soft"?low:s.choice==="hard"?high:s.choice==="actual"?m.current.raised:
        s.value===1000?scale:scale*BigInt(s.value)/1000n);
      const p=presaleEconomics(input,{raise:demand,now}).selected;
      const end=demand>scale?demand:scale;
      const amount=whole(demand,m.quoteUnit)+" "+q;
      el("ecRaise").textContent=amount;
      range.value=s.choice || personalDemand!=null?Number((demand*1000n+end/2n)/end):s.value;
      range.setAttribute("aria-valuetext",amount);
      if (editable) {
        for (const [name,id,allowed] of [["soft","ecSoft",demand>0n && demand<=high && demand!==low],
            ["hard","ecHard",demand>=low && demand>=m.walletCap && demand!==high]]) {
          const button=el(id);
          button.disabled=!allowed;
          button.setAttribute("aria-label",`Set ${amount} as ${name} cap`);
          button.onclick=()=>{
            if (!allowed || !root.isConnected) return;
            s.choice=name;
            onCap(name,demand);
          };
        }
      }
      root.querySelector(".ec-ticks span:last-child").textContent=money(end);
      for (const b of root.querySelectorAll("[data-ec-choose]")) b.setAttribute("aria-pressed",String(personalDemand==null && b.dataset.ecChoose===s.choice));
      const x=a=>600*ratio(a.demand,end),y=a=>116-108*ratio(a.used,high);
      const guide=`<rect x="0" y="8" width="${x(m.soft)}" height="108" fill="var(--warn)" opacity=".075"/>
        <path d="M0 116H${x(m.soft)}V${y(m.soft)}" fill="none" stroke="var(--warn-ink)" stroke-width="1.5" stroke-dasharray="4 3"/>
        <path d="M${x(m.hard)} 8V116" fill="none" stroke="var(--ink-3)" stroke-dasharray="4 3"/>`;
      el("ecPlot").innerHTML=chart("sale",[m.soft,m.hard,{...m.hard,demand:end}],x,y,p,guide)+
        `<span>Price per token</span>`;
      el("ecValues").innerHTML=item("Tokens sold",tokens(p.sold))+item(compare?"Sale price":"Price per token",p.price?price(p.price):"—")+
        item("To the pool",money(p.poolQuote))+item(compare?"Sale FDV¹":"Implied market cap¹",value(p.fdv))+
        item("Launch fee · 5%",exactMoney(p.fee))+item(m.quoteInfo?.transferFee?"Refunds before fees":"For refunds",money(p.refund))+
        (compare?item("Est. pool price",p.poolPrice?price(p.poolPrice):"—")+item("Est. pool FDV¹",value(p.poolFdv))+
          item("Pool vs. sale",priceGap(p)||"—"):"")+
        (m.protocol?item("To the protocol",money(p.protocolCredit)):"")+
        (m.walletCapBps ? item("Limit per wallet",exactMoney(p.walletLimit)) : "")+
        (capped?item("Minimum wallets",p.minWallets.toLocaleString("en-US"))+
          item("Max tokens per wallet",p.sold?walletTokens(p.maxWalletTokens):"—"):"");
      el("ecStatus").textContent=!p.used?"Below the soft cap. If the sale closes here, contributors can request a refund and the pool stays closed.":
        p.excess?"Only "+money(p.used)+" sets the price. Contributors can claim back a proportional share of the excess.":
        m.fill?(scheduled?"Deposits stop at the hard cap. The earliest launch stays at the scheduled close.":"The sale can finalize as soon as the hard cap is reached."):"At the hard cap the price stops rising. Contributions above it are refunded proportionally.";
      if(m.quoteInfo?.transferFee)el("ecStatus").textContent+=" Caps use credited amounts. Pool funding uses current fees. Refunds and excess can incur a second fee.";
      curve=poolCurve(input,demand,{steps:100,now});
      el("ecPoolOpen").innerHTML=p.used?`<p>The pool receives up to <b>${money(p.poolQuote)}</b> and <b>${tokens(p.netPoolTokens)} tokens</b>${m.tax || m.quoteInfo?.transferFee ? " after current token fees" : ""}. ${m.virtualA || m.virtualB ? "Including virtual reserves, the" : "The"} estimated opening price is <b>${p.poolPrice ? price(p.poolPrice) : "—"}</b> per token.</p>`:
        "<p>Choose a raise at or above the soft cap to model the opening pool.</p>";
      if (p.used && !p.poolFunded) el("ecPoolOpen").textContent=p.netPoolTokens ? "This raise rounds the pool’s quote allocation down to zero." : "The transfer tax leaves no tokens for the pool.";
      else if (p.used && !curve.supported) el("ecPoolOpen").innerHTML+="<p>"+curve.reason+"</p>";
      el("ecPoolSimulator").hidden=!curve.supported;
      paintPool();
    }
    for(const btn of root.querySelectorAll("[data-ec-choose]")) btn.onclick=()=>{s.choice=btn.dataset.ecChoose;paint();};
    range.oninput=()=>{s.choice=null;s.value=Number(range.value);paint();};
    after.ontoggle=()=>{if(after.isConnected) s.open=after.open;};
    for (const [plot,slider] of [[el("ecPlot"),range],[el("ecPoolPlot"),buy]]) {
      plot.onclick=e=>{
        const {left,width}=plot.getBoundingClientRect();
        if(!width) return;
        slider.value=String(Math.round(Number(slider.max)*(e.clientX-left)/width));
        slider.oninput();
      };
    }
    buy.oninput=()=>{s.pool=Number(buy.value);paintPool();};
    paint();
    // Only an explicit click on a sale estimate drives the price preview.
    // Exact base units bypass the 1,000 slider steps and draft cap editor.
    if (input.state != null && !editable) return demand => {
      if (!root.isConnected || demand == null || demand < 0n || demand > (m.fill ? high : MAX)) return;
      scale = demand > upper ? demand : upper;
      paint(demand);
      root.tabIndex = -1;
      root.focus({preventScroll:true});
      root.scrollIntoView({block:"start"});
    };
  }
  return {body,bind};
}
