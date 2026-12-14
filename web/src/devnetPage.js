import {statementArchive} from "./sponsor.js";
import {isKey,SYSTEM} from "./market.js";
import {DEV,devnetDeployment} from "./devnet.js";

export const devnetPath=path=>/^\/devnet(?:\/|$)/.test(path);
export const devnetPage=where=>where.hostname==="proofs.leanclient.app" && devnetPath(where.pathname);
export const marketLink=href=>/^\/(bounties|checker|treasury)(?:[/?#]|$)/.test(href)?"/devnet"+href:href;
export function checkDevnetConfig(c,action) {
  if (!devnetDeployment(c)) throw Error("Could not verify the devnet deployment. Refresh the page.");
  if (action && c.devnet[action]!==true) throw Error("Devnet checking is temporarily unavailable. Existing commitments can still be revealed.");
  return c;
}
export function devnetWallet(account) {
  if (!account?.chains?.includes("solana:devnet")) throw Error("Select a Solana devnet account in your wallet.");
}
export async function devnetStatement(program,title,description,source) {
  if (!isKey(program) || program===SYSTEM) throw Error("Enter your devnet program address.");
  if (!title.trim() || title.length>120) throw Error("Give this bounty a short title.");
  if (!source.trim()) throw Error("Paste a Lean statement defining Bounty.Target.");
  return statementArchive({version:1,env:DEV.environment,cluster:DEV.cluster,program},title,description,source);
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
  $("fSmall").checked = true;
  $("positions").hidden = true;
  $("bLead").textContent="Test an invariant for your Solana program. Post a bounty or submit a Lean proof using devnet funds.";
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
    <label class="field">Title<input id="dnTitle" maxlength="120" placeholder="Withdrawals preserve the reserve"></label>
    <label class="field">What does this establish?<textarea id="dnNotes" rows="2"></textarea></label>
    <label class="field">Bounty.lean<textarea id="dnSource" rows="5" spellcheck="false" placeholder="def Bounty.Target : Prop := …"></textarea></label>
    <button type="button" class="smallbtn" id="dnBuild">Use this statement</button>
    <p class="note" id="dnError" role="status"></p>`;
  $("pkgDrop").before(editor,hint);
  editor.oninput=()=>{resetPackage();$("dnError").textContent="";};
  $("dnBuild").onclick=async()=>{
    $("dnBuild").disabled=true;
    try {
      const blob=await devnetStatement($("dnProgram").value.trim(),$("dnTitle").value,$("dnNotes").value,$("dnSource").value);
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
    <p>Ask for <code>list_bounties</code> and <code>get_bounty</code> with your devnet public address. Verify the statement and environment. Build your solution in isolation.</p>
    <p>Use <code>prepare_submission</code>, review and sign in your wallet, then call <code>get_submission</code> and <code>reveal_submission</code> with the exact archive within five minutes. Never share private keys.</p>`;
  agents.replaceWith(guide);
  $("bStats").hidden=true;
  document.querySelector('[data-view="dir"]').textContent="Mainnet directory";
  $("watchCmd").closest(".sec").hidden=true;
  document.querySelector("#view-checker .how li:last-child span").textContent="The earliest accepted proof wins after earlier submissions resolve. The signer awards it automatically. Anyone can release the payout after the 60-second review window.";
}
