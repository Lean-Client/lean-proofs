import {sourceFields, mountSource} from "./sourceUI.js";
import {statementArchive} from "./sponsor.js";
import {isKey,SYSTEM} from "./market.js";
import {DEV,devnetDeployment} from "./devnet.js";

export const devnetPath=path=>/^\/devnet(?:\/|$)/.test(path);
export const devnetPage=where=>where.hostname==="proofs.leanclient.app" && devnetPath(where.pathname);
export function marketLink(href) {
  if (/^\/#(?:list|read|assumptions)$/.test(href)) return "/devnet/directory"+href.slice(1);
  return /^\/(bounties|checker|treasury|directory|proofs\/[0-9a-f]{64}|p)(?:[/?#]|$)/.test(href)?"/devnet"+href:href;
}
// Switch the entire document. Wallet, API, proof signer and forms are specific
// to each deployment. Never carry program IDs, files or URL parameters across.
export function proofNetwork(devnet, action="directory") {
  const main="https://leanclient.app", test="https://proofs.leanclient.app/devnet";
  const submit=action==="submit", hash=action==="list"?"#list":"";
  const other=devnet ? main+(submit?"/directory/submit":"/proofs"+hash)
                     : test+"/directory"+(submit?"/submit":hash);
  const item=(active,label)=>active ? `<span aria-current="page">${label}</span>` :
    `<a href="${other}" referrerpolicy="no-referrer">${label}</a>`;
  return `<nav class="proof-network" aria-label="Proof network">
    <strong>Network</strong><div>${item(!devnet,"Mainnet")}${item(devnet,"Devnet")}</div>
  </nav>`;
}
export function checkDevnetConfig(c,action) {
  if (!devnetDeployment(c)) throw Error("Could not verify the devnet deployment. Refresh the page.");
  if (action && c.devnet[action]!==true) throw Error("Devnet checking is temporarily unavailable. Existing commitments can still be revealed.");
  return c;
}
export function devnetWallet(account) {
  if (!account?.chains?.includes("solana:devnet")) throw Error("Select a Solana devnet account in your wallet.");
}
export async function devnetStatement(program,title,description,source,context) {
  if (!isKey(program) || program===SYSTEM) throw Error("Enter your devnet program address.");
  if (!title.trim() || title.length>120) throw Error("Give this bounty a short title.");
  if (!source.trim()) throw Error("Paste a Lean statement defining Bounty.Target.");
  return statementArchive({version:1,env:DEV.environment,cluster:DEV.cluster,program},title,description,source,context);
}
export function devnetChrome($,selectPackage,resetPackage) {
  document.documentElement.classList.add("devnet-page");
  const description=document.querySelector('link[rel="service-desc"]');
  if (description) { description.href=DEV.api+"/api/config"; description.title="Devnet proof market"; }
  const options=$("tVault").querySelectorAll("button");
  options[0].textContent="Shared vault";
  options[1].textContent="Custom expiry";
  for (const a of document.querySelectorAll('a[href^="/"]')) a.setAttribute("href",marketLink(a.getAttribute("href")));
  $("sbOpen").hidden = false;
  const submit=document.createElement("a");
  submit.href="/devnet/directory/submit";
  submit.textContent="Submit a free proof";
  submit.dataset.view="free";
  $("sbOpen").before(submit);
  const tab=document.querySelector('.tabs [data-view="dir"]');
  tab.href="/devnet/directory";
  const freeTab=submit.cloneNode(true);
  freeTab.textContent="Submit proof";
  tab.after(freeTab);
  const more=document.querySelector(".tabs .more-nav > div");
  for(const a of document.querySelectorAll('.tabs > a[href^="https:"]')) more.append(a);
  const main=document.createElement("a");
  main.href="https://leanclient.app/proofs";main.textContent="Mainnet directory";
  more.prepend(main);
  document.querySelector(".brand").href="/devnet/directory";
  $("lpCluster").replaceChildren(new Option("Devnet",DEV.cluster));
  $("lpCluster").disabled=true;
  $("dCluster").hidden=true;
  $("sbDirectoryLinks").hidden=false;
  const list=document.createElement("a");
  list.href="/devnet/directory#list";
  list.textContent="List a program";
  $("sbDirectoryLinks").firstElementChild.after(list);
  $("sbDirectoryLinks").querySelector('a[href="/invariants"]')?.remove();
  document.querySelector("#view-dir h1").textContent="Devnet proof directory";
  document.querySelector("#view-dir h1 + p").textContent="List a Solana devnet program or publish a Lean proof for free. Only bounties use test funds.";
  $("fSmall").checked = true;
  $("positions").hidden = true;
  $("bLead").textContent="Publish a proof without a bounty or use test SOL to reward a proof about your devnet program.";
  document.querySelector("#view-browse h1").textContent="Devnet bounties";
  document.querySelector("#view-post h1").textContent="Open a devnet bounty";
  document.querySelector("#view-post .explain p").textContent="Use your devnet program address and test funds. Sign the package first, then review the amount before funding.";
  const hint=document.createElement("p");
  hint.className="note";
  hint.textContent='In bounty.json set "cluster" to "devnet" and "env" to "'+DEV.environment+'".';
  const editor=document.createElement("details");
  editor.className="devnet-form";
  editor.innerHTML=`<summary>Write a model statement</summary>
    <p class="note">A model proof covers the theorem you write. To pin compiled program bytes, upload a package with program.so instead.</p>
    <label class="field">Devnet program address<input id="dnProgram" autocomplete="off" spellcheck="false"></label>
    ${sourceFields("dn",false)}
    <label class="field">Title<input id="dnTitle" maxlength="120" placeholder="Withdrawals preserve the reserve"></label>
    <label class="field">What does this establish?<textarea id="dnNotes" rows="2"></textarea></label>
    <label class="field">Bounty.lean<textarea id="dnSource" rows="5" spellcheck="false" placeholder="def Bounty.Target : Prop := …"></textarea></label>
    <button type="button" class="smallbtn" id="dnBuild">Use this statement</button>
    <p class="note" id="dnError" role="status"></p>`;
  $("pkgDrop").before(editor,hint);
  const context=mountSource(name=>editor.querySelector("#dn"+name));
  editor.oninput=()=>{resetPackage();$("dnError").textContent="";};
  $("dnBuild").onclick=async()=>{
    $("dnBuild").disabled=true;
    try {
      const blob=await devnetStatement($("dnProgram").value.trim(),$("dnTitle").value,$("dnNotes").value,$("dnSource").value,await context());
      if (await selectPackage(blob)) editor.open=false;
    } catch(e) { $("dnError").textContent=e.message; }
    finally { $("dnBuild").disabled=false; }
  };
  const agents=document.querySelector("#view-browse .proof-actions a[href='/agents']");
  const guide=document.createElement("details");
  guide.className="devnet-form"; guide.id="devnetAgents";
  guide.innerHTML=`<summary>Use an agent on devnet</summary>
    <p>Connect your MCP client to <code>https://proofs.leanclient.app/devnet/mcp</code>. In Claude Code, run</p>
    <pre>claude mcp add --transport http lean-proofs-devnet https://proofs.leanclient.app/devnet/mcp</pre>
    <p>For unpaid proofs use <code>prepare_free_proof</code> and <code>get_free_proof</code>. Sign the two messages locally. No deposit or transaction is required.</p>
    <p>For bounties ask for <code>list_bounties</code> and <code>get_bounty</code> with your devnet public address. Verify the statement and environment. Build your solution in isolation.</p>
    <p>Use <code>prepare_submission</code>, review and sign in your wallet, then call <code>get_submission</code> and <code>reveal_submission</code> with the exact archive within five minutes. Never share private keys.</p>`;
  agents.replaceWith(guide);
  $("bStats").hidden=true;
  $("watchCmd").closest(".sec").hidden=true;
  document.querySelector("#view-checker .how li:last-child span").textContent="The earliest accepted proof wins after earlier submissions resolve. The signer awards it automatically. Anyone can release the payout after the 60-second review window.";
}
