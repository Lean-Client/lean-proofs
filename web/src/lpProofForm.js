// Only the sale address and one of two built-in policies select a statement.
// The trusted builder reads the deployment. No source or binary comes from a link.
import {FIRST} from "./firstVault.js";
import {LIMITS,checkPackage} from "./pkg.js";
import {SponsorError,requireThat,validAddress} from "./sponsor.js";
import {SYSTEM} from "./market.js";

export const lpProofForm = `<details class="fp-lp" id="fpLp">
  <summary>Prove LP restrictions <small>Optional</small></summary>
  <p>Generate a Lean statement from the deployed code of the program that receives the liquidity position. <a class="sb-link" id="fpLpGuide" href="https://leanclient.app/docs#lp-proofs" target="_blank" rel="noopener noreferrer">LP proof guide ↗</a></p>
  <div class="field"><label for="fpLpSale">Fair Launch address</label>
    <input id="fpLpSale" maxlength="44" autocomplete="off" spellcheck="false" autocapitalize="off" placeholder="Paste the sale address"></div>
  <div class="field"><label for="fpLpPolicy">Restriction to prove</label>
    <select id="fpLpPolicy" aria-describedby="fpLpScope">
      <option value="no-sign">No signing for the LP</option>
      <option value="fees">Direct fee claims only</option>
    </select></div>
  <p id="fpLpScope"></p>
  <p>Even an accepted proof needs a live position check to confirm who holds the LP today.</p>
  <button type="button" class="fp-lp-button" id="fpLpPrepare">Prepare statement</button>
  <p role="status" id="fpLpStatus"></p>
  <button type="button" class="sb-link" id="fpLpClear" hidden>Return to a custom statement</button>
  <div id="fpLpResult" hidden>
    <strong id="fpLpLabel"></strong>
    <dl><dt>Recipient program</dt><dd id="fpLpProgram"></dd><dt>LP recipient</dt><dd id="fpLpRecipient"></dd></dl>
    <details><summary>Review statement and hashes</summary><p id="fpLpDescription"></p><pre class="src" id="fpLpPreview" tabindex="0"></pre></details>
    <div class="sb-helper">
      <button class="fp-lp-button" type="button" id="fpLpUse">Use this statement</button>
      <button class="sb-link" type="button" id="fpLpSave">Download .tar.gz ↓</button>
    </div>
    <p id="fpLpNext"></p>
    <details><summary>How to prove this locally</summary>
      <p>Download and extract the statement. Keep its files unchanged. In a Lean 4.36.0 project with the
        <a href="https://github.com/Lean-Client/lean-solana-kit/tree/490190a5da8e195a93a172203863c15a6e5abf7f" target="_blank" rel="noopener noreferrer">pinned Solana kit</a>
        built with <code>lake build Kit Spec</code>, set <code>KIT</code> to its absolute path. From the extracted folder, run</p>
      <pre class="src" tabindex="0">export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
mkdir -p Bounty
node "$KIT/scripts/spec-gen.mjs" program.so prog &gt; Bounty/Built.lean
export LEAN_PATH=".:$KIT/.lake/build/lib/lean:$KIT/.lake/packages/lean-svm/.lake/build/lib/lean"
lean -j 2 -o Bounty/Built.olean Bounty/Built.lean
lean -j 2 -o Bounty.olean Bounty.lean</pre>
      <p>In <code>Solution.lean</code>, import <code>Bounty</code> and prove <code>theorem Solution.target : Bounty.Target</code>.
        Cover every reachable call, including admin and error paths. A proof about a separate model will not match.</p>
      <p>Check with <code>lean -j 2 Solution.lean</code>. Choose “Use this statement” and paste the proof into step 3.
        The checker generates <code>Bounty/Built.lean</code> independently. Leave it out of your upload.</p>
    </details>
  </div>
</details>`;

const address=s=>validAddress(s) && s!==SYSTEM;
const policyText={
  "no-sign":"The program cannot request the LP recipient’s signature when calling another program.",
  fees:"The program may sign only a direct fee claim, assuming the specified venue code and behavior."
};

export function mountLpProof({$,ctx,params,apply,editable}) {
  const sale=$("LpSale"), policy=$("LpPolicy"), prepare=$("LpPrepare"), result=$("LpResult");
  const linked=params.has("lp"), target=params.get("program");
  let revision=0, prepared=null, applied=false;
  function note(msg,error=false) {
    $("LpStatus").textContent=msg;
    $("LpStatus").classList.toggle("bad",error);
  }
  function reset(){
    revision++;
    prepared=null;
    result.hidden=true;
    prepare.disabled=false;
    prepare.textContent="Prepare statement";
    $("LpScope").textContent=policyText[policy.value] || "";
    const context=address(sale.value.trim()) && Object.hasOwn(policyText,policy.value)
      ? "?lp="+sale.value.trim()+"&policy="+policy.value : "";
    $("LpGuide").href="https://leanclient.app/docs"+context+"#lp-proofs";
    note("");
  }
  function matches(p) {
    requireThat(address(p.program) && (!target || target===p.program) &&
      (!$("Program").value.trim() || $("Program").value.trim()===p.program),
      "The program does not match this sale’s LP recipient. Check both addresses before continuing.");
  }
  if(!linked && params.get("template")==="lp"){
    $("Lp").open=true;
    if(params.get("policy")==="fees")policy.value="fees";
  }
  if(linked){
    $("Lp").open=true;
    if(address(params.get("lp")))sale.value=params.get("lp");
    if(params.has("policy"))policy.value=params.get("policy");
  }
  reset();
  const invalidLink=linked && (["lp","program","policy"].some(k=>params.getAll(k).length>1) ||
    !address(params.get("lp")) || params.has("program") && !address(target) || !policy.value);
  if(invalidLink){
    note("Invalid LP proof link. Open the mainnet proof form without the link and enter the sale address.",true);
    prepare.disabled=true;
  }else for(const field of [sale,policy,$("Program")])field.addEventListener("input",reset);

  prepare.onclick=async()=>{
    if(invalidLink || !editable() || prepare.disabled)return;
    reset();
    const version=revision, id=sale.value.trim(), mode=policy.value;
    const current=()=>revision===version && prepare.isConnected && editable();
    try{
      requireThat(address(id),"Enter a valid mainnet Fair Launch address.");
      requireThat(Object.hasOwn(policyText,mode),"Select a restriction.");
      if(target && $("Program").value.trim()!==target)throw new SponsorError("The program differs from the linked program.");
      prepare.disabled=true;
      prepare.textContent="Preparing…";
      note("Reading the mainnet sale and checking the deployed program…");
      const p=await ctx.prepareLp(id,mode);
      if(!current())return;
      matches(p);
      requireThat(p.policy===mode && address(p.recipient) && p.archive instanceof Blob &&
        typeof p.statement==="string" && (p.solution===null || typeof p.solution==="string"),
        "The prepared statement does not match this request.");
      const {entries}=await ctx.readFile(p.archive,LIMITS.package);
      const pkg=await checkPackage(entries);
      if(!current())return;
      requireThat(pkg.meta.program===p.program && pkg.meta.cluster==="mainnet-beta" && pkg.meta.env===FIRST.environment &&
        pkg.buildHash && pkg.buildHash===p.buildHash && pkg.statementHash===p.statementHash &&
        new TextDecoder().decode(pkg.files.find(f=>f.path==="Bounty.lean").data)===p.statement,
        "The generated package failed its local check. Nothing was uploaded.");
      prepared=p;
      $("LpLabel").textContent=policy.selectedOptions[0].textContent;
      $("LpDescription").textContent=p.description;
      $("LpProgram").textContent=p.program;
      $("LpRecipient").textContent=p.recipient;
      $("LpPreview").textContent=["Statement SHA-256",p.statementHash,"Program SHA-256",p.buildHash,"","Bounty.lean",p.statement].join("\n");
      $("LpNext").textContent=p.solution?"A proof template is available. We’ll fill an empty proof editor for you to review.":
        "Write your proof in Solution.lean or upload your solution archive in step 3.";
      result.hidden=false;
      note("Statement and program checked locally. Nothing uploaded.");
    }catch(e){
      if(current())note(e instanceof SponsorError?e.message:"Could not verify this sale and program. Check the addresses and try again.",true);
    }finally{
      if(revision===version){prepare.disabled=false;prepare.textContent="Prepare statement";}
    }
  };
  $("LpClear").onclick=()=>{
    if(linked || !editable())return;
    applied=false;
    $("LpClear").hidden=true;
    $("StatementWrite").click();
    reset();
    note("Custom statement selected. Your LP archive remains available under Upload archive.");
  };
  $("LpSave").onclick=()=>{
    if(!prepared)return;
    const a=document.createElement("a");
    a.download="lp-statement.tar.gz";
    a.href=URL.createObjectURL(prepared.archive);
    a.click();
    setTimeout(()=>URL.revokeObjectURL(a.href),1000);
  };
  $("LpUse").onclick=()=>{
    if(!prepared || !editable())return;
    try {
      matches(prepared);
      if(!apply(prepared))return;
      applied=true;
      $("LpClear").hidden=linked;
      note("Statement loaded in step 2. Review the proof in step 3 before signing.");
    }catch(e){
      note(e instanceof SponsorError?e.message:"Download the archive and choose it in step 2.",true);
    }
  };
  return s=>{
    if(!linked && !applied)return;
    requireThat(prepared && !invalidLink,"Prepare the LP statement before publishing, or open the regular proof form.");
    matches(prepared);
    requireThat(s.programId===prepared.program && s.statementHash===prepared.statementHash &&
      s.buildHash===prepared.buildHash,"Use the prepared LP archive. Your files differ from the fixed statement.");
  };
}
