import {agentReview,verificationSummary,venueChecks,venuesFor} from "./presaleVerification.js";
import {activityDisclosure,wireLaunchActivity} from "./walletActivityPanel.js";
import {icon} from "./ui.js";

const topics=["token","liquidity","upgrades","proofs"];
const expiry=90000;
const timestamp=ms=>new Date(ms).toLocaleTimeString([],{hour:"2-digit",minute:"2-digit",second:"2-digit"});
const statusText=s=>s.frozen===true?"Frozen":s.frozen===false?"Upgradeable":"Unknown";
function venueCopy(results){
  if(!results)return "Checking venue…";
  const mutable=results.find(v=>v.frozen===false);
  if(mutable)return mutable.title+" can change";
  if(results.some(v=>v.frozen==null))return "Venue status unknown";
  return results.map(v=>v.title).join(" + ")+" frozen";
}

export function launchEvidencePanel(r,source,limit,{esc,acct,dirLink,prog}){
  const {l,cluster:c}=r,mainnet=c==="mainnet-beta";
  const {terms,...sections}=verificationSummary(r,source,limit);
  const linked=sections.upgrades.rows[1];
  const refs={sale:r.address,mint:l.mint,program:r.program,protocol:l.protocol?.program};
  const render=([title,tone,status,text,ref,power,hook])=>{
    const link=ref==="source"?
      (source?'<a href="'+esc(source.guide)+'">Replay instructions ↗</a> · ':"")+dirLink(r.program,c,"Proof directory ↗"):
      acct(refs[ref],c,ref==="mint"?"Mint ↗":ref==="sale"?"Sale ↗":"Program ↗");
    const lp=title==="Pool liquidity"&&l.terms.lpLock!==2&&l.terms.lpDest;
    const receipt=ref==="source"?sections.proofs.receipts:0;
    return `<div class="lv-row">
      <div><strong>${esc(title)}</strong><span class="lv-result ${tone}">${esc(status)}</span></div>
      <p>${esc(text)}${lp?" Recorded recipient "+acct(lp,c)+".":""}${power?" Authority "+acct(power,c)+".":""}${hook?" Hook "+acct(hook,c)+".":""}</p>
      ${ref==="program"&&prog?.build?"<code>Published SHA-256 "+esc(prog.build)+"</code>":""}
      ${ref==="source"?'<p>These checks do not prove the compiled program or the external venue. '+(receipt?receipt+' signed record'+(receipt===1?'':'s')+' verified for individual rules on this build.':'')+'</p>':""}
      ${link}</div>`;
  };
  return `<section class="card panel checks sale-verification" aria-labelledby="lvTitle">
    <div class="lv-head"><h3 id="lvTitle">Verification</h3>
      <span class="lv-at">Snapshot · ${esc(timestamp(r.checkedAt))}</span></div>
    <p role="status" class="lv-stale" hidden>These observations may be out of date. Refresh the sale before acting.</p>
    <div class="lv-grid" role="group" aria-label="Inspect evidence and limits">
      ${topics.map(id=>{
        const t=sections[id];
        return `<button type="button" data-lv-topic="${id}" id="lv-${id}" aria-controls="lv-details-${id}" aria-expanded="false">
          <span>${t.title}${icon("down")}</span>
          <strong class="lv-result ${t.tone}">${esc(t.headline)}</strong>
          <small>${id==="upgrades"?esc(venueCopy(r.venueResults)):esc(t.sub)}</small>
          ${id==="upgrades"&&linked?'<small class="lv-protocol">Protocol · '+esc(linked[2])+'</small>':""}
        </button>`;
      }).join("")}
    </div>
    ${topics.map(id=>`<div hidden class="lv-details" id="lv-details-${id}" role="region" aria-labelledby="lv-${id}">
      ${sections[id].rows.map(render).join("")}
      ${id==="upgrades"?'<div data-lv-venue></div>':""}
    </div>`).join("")}
    ${mainnet?activityDisclosure:""}
    <details class="lv-terms"><summary>Team allocation and wallet limit</summary>${terms.map(render).join("")}</details>
    <div class="lv-agent">
      <div><strong>Verify with my agent</strong>
        <p>Paste the prompt into an agent connected to <a href="https://leanclient.app/agents">Lean MCP</a>. No wallet needed.</p></div>
      <button type="button" class="go ghost" data-copy="lReviewPrompt">${icon("copy")} Copy prompt</button>
      <details><summary>View prompt</summary><p id="lReviewPrompt">${esc(agentReview(r))}</p></details>
    </div>
    <p class="lnet">${mainnet?"<b>Mainnet · real funds.</b>":"Devnet · test tokens only."} Check the mint ${acct(l.mint,c)}. Names can be copied.
    ${mainnet&&!(r.facts?.frozen&&r.facts?.match&&!r.facts?.problem&&!r.facts?.authority)?'<b class="bad">Transactions are disabled until the frozen build is confirmed.</b>':""}</p>
  </section>`;
}

// Keep the four answers readable without opening the detailed rows. Venue
// observations are separate, read-only and never delay the contribution form.
export function wireLaunchEvidence(root,r,{read,esc,acct,openDx}){
  const cache=r.cluster+"/"+r.address+"/verification";
  const buttons=root.querySelectorAll("[data-lv-topic]");
  function select(id){
    openDx[cache]=id;
    for(const b of buttons){
      const active=b.dataset.lvTopic===id;
      b.setAttribute("aria-expanded",String(active));
      root.querySelector("#"+b.getAttribute("aria-controls")).hidden=!active;
    }
  }
  select(openDx[cache]);
  wireLaunchActivity(root,r,acct);
  for(const b of buttons)b.onclick=()=>select(b.dataset.lvTopic===openDx[cache]?null:b.dataset.lvTopic);
  for(const sel of [".lv-terms",".lv-agent details"]){
    const detail=root.querySelector(sel);
    detail.open=!!openDx[cache+sel];
    detail.ontoggle=()=>{if(root.isConnected)openDx[cache+sel]=detail.open;};
  }
  const elapsed=Math.max(Date.now()-r.checkedAt,Math.abs(Date.now()-r.now*1000));
  const stale=()=>{
    if(!root.isConnected)return;
    root.classList.add("lv-old");
    root.querySelector(".lv-stale").hidden=false;
  };
  if(!Number.isFinite(elapsed)||elapsed>expiry)stale();
  else setTimeout(stale,expiry-elapsed);
  const show=results=>{
    if(!root.isConnected)return;
    const venue=root.querySelector("#lv-upgrades small");
    venue.textContent=venueCopy(results);
    venue.classList.toggle("warn",results.some(x=>x.frozen===false));
    root.querySelector("[data-lv-venue]").innerHTML=results.map(v=>
      `<div class="lv-row"><div><strong>${esc(v.title)}</strong><span class="lv-result ${v.frozen===false?"warn":"none"}">${statusText(v)}</span></div>
       <p>${v.frozen==null?"Could not confirm this program’s upgrade status.":v.frozen?"The finalized loader header has no upgrade authority.":"An upgrade could change how the venue handles funds. Authority "+acct(v.authority,r.cluster)+"."}</p>
       ${acct(v.address,r.cluster,"Program ↗")}</div>`).join("");
  };
  if(r.venueResults)show(r.venueResults);
  else{
    root.querySelector("[data-lv-venue]").textContent="Checking venue…";
    r.venueRead??=venueChecks(read,venuesFor(r.l,r.cluster));
    r.venueRead.then(results=>{r.venueResults=results;show(results);});
  }
}
