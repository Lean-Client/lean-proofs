import { options, languages, languageHint, citationText } from "./programSource.js";
import { SponsorError, requireThat } from "./sponsor.js";
import { hex, sha256 } from "./market.js";

export function sourceFields(key,binary=true) {
  return `<div class="source-fields">
    <div class="field"><label for="${key}Language">Program language <small>Optional</small></label>
      <select id="${key}Language"><option value="">Any language</option>${options}</select></div>
    <p id="${key}Hint" class="sb-note" aria-live="polite"></p>
    <p id="${key}Study" class="sb-note" hidden><a class="sb-link" href="https://github.com/Lean-Client/lean-rattle/blob/d9db05979dbe443e50ad96aaa45c0f5a1b36365a/STUDY.md" target="_blank" rel="noopener noreferrer">See Rattle and Lean implementations side by side ↗</a></p>
    <details id="${key}Ref"><summary>Add source details${binary?" or a build":""}</summary>
      <p class="sb-note">These references become public with the statement. They help others review how the model relates to the code.</p>
      <div class="field"><label for="${key}Repo">Public repository</label>
        <input id="${key}Repo" autocomplete="off" spellcheck="false" maxlength="248" placeholder="https://github.com/owner/repo"></div>
      <div class="field"><label for="${key}Commit">Full commit ID</label>
        <input id="${key}Commit" maxlength="40" placeholder="40 hex characters" spellcheck="false" autocomplete="off"></div>
      <div class="field"><label for="${key}Path">Source file path</label>
        <input id="${key}Path" maxlength="240" placeholder="src/lib.rt" spellcheck="false" autocomplete="off"></div>
      <div class="field"><label for="${key}Local">Hash a local source file</label>
        <input id="${key}Local" type="file"></div>
      <p class="sb-note">Only the path and SHA-256 appear in the statement. The source file stays in your browser.</p>
      <output id="${key}Digest" class="src-digest"></output>
      ${binary ? `<div class="field"><label for="${key}Binary">Publish compiled program (.so)</label>
        <input type="file" id="${key}Binary" accept=".so"></div>
        <output class="src-digest" id="${key}BuildDigest"></output>\n        <p class="sb-note">The binary is public. It must match the deployment at preflight. Matching bytes alone cannot establish that the model describes the code.</p>` : ""}
      <button class="sb-link" type="button" id="${key}Clear">Clear source details${binary?" and build":""}</button>
    </details>
  </div>`;
}

async function bytes(file) {
  requireThat(file.size>0 && file.size<=10*1024*1024,"Choose a nonempty file up to 10 MiB.");
  try { return new Uint8Array(await file.arrayBuffer()); }
  catch { throw new SponsorError("Could not read the selected file. Choose it again."); }
}

export function mountSource($) {
  const language=$("Language"), local=$("Local"), binary=$("Binary"), digest=$("Digest"), path=$("Path");
  const seed=new URLSearchParams(location.search).get("language");
  if(languages.includes(seed)) language.value=seed;
  const update=()=>{
    $("Hint").textContent=languageHint(language.value);
    $("Study").hidden=language.value!=="Rattle";
    path.placeholder=({Lean:"Program/Main.lean",Rust:"src/lib.rs",Rattle:"src/lib.rt"})[language.value] || "src/program";
  };
  language.onchange=update;
  update();
  let previous="";
  local.onchange=async()=>{
    const f=local.files[0];
    digest.textContent="";
    if (!path.value || path.value===previous) path.value=f?.name || "";
    previous=f?.name || "";
    if (!f) return;
    try {
      const hash=hex(sha256(await bytes(f)));
      if(local.files[0]===f) digest.textContent="SHA-256 · "+hash;
    } catch(e) { if(local.files[0]===f) digest.textContent=e.message; }
  };
  if(binary) binary.onchange=async()=>{
    const f=binary.files[0], output=$("BuildDigest");
    output.textContent="";
    if(!f) return;
    try {
      const hash=hex(sha256(await bytes(f)));
      if(binary.files[0]===f) output.textContent="Public build SHA-256 · "+hash;
    } catch(e) { if(binary.files[0]===f) output.textContent=e.message; }
  };
  $("Clear").onclick=()=>{
    if(binary) $("BuildDigest").textContent="";
    for(const el of [$("Repo"),$("Commit"),path,local,binary]) if(el) el.value="";
    digest.textContent=previous="";
    local.dispatchEvent(new Event("input",{bubbles:true}));
  };
  return async()=>{
    const f=local.files[0], so=binary?.files[0], repo=$("Repo").value.trim().replace(/\/$/,"") || undefined;
    const commit=$("Commit").value.trim().toLowerCase() || undefined;
    const cited={language:language.value,repo,commit,path:path.value.trim() || undefined};
    if(f) {
      requireThat(cited.path?.split("/").pop()===f.name,"The source path must end with the name of the selected file.");
      cited.sha256=hex(sha256(await bytes(f)));
    }
    return {citation:cited.language || repo || commit || cited.path ? cited : undefined,
      binary:so ? await bytes(so) : undefined};
  };
}

// Only call with a citation parsed from a hash-checked statement.
export function sourcePanel(c) {
  const box=document.createElement("div");
  box.className="proof-citation";
  const text=document.createElement("p");
  text.textContent=citationText(c);
  box.append(text);
  if(c.repo) {
    const a=document.createElement("a");
    const mode=c.path?"blob":"tree";
    const route=c.repo.startsWith("https://gitlab.com/")?"/-/"+mode:
      c.repo.startsWith("https://codeberg.org/")?"/src/commit":"/"+mode;
    a.href=c.repo+route+"/"+c.commit+(c.path?"/"+c.path:"");
    a.className="sb-link";
    a.rel="noopener noreferrer";
    a.target="_blank";
    a.textContent="Open cited revision ↗";
    box.append(a);
  }
  if(c.sha256) {
    const label=document.createElement("label"), file=document.createElement("input"), note=document.createElement("output");
    label.textContent="Compare a local source file without uploading it";
    file.type="file";
    file.onchange=async()=>{
      const f=file.files[0];
      note.textContent="";
      if(!f) return;
      try {
        const match=hex(sha256(await bytes(f)))===c.sha256;
        if(file.files[0]===f) note.textContent=match?"File matches the cited SHA-256.":"File differs from the cited SHA-256.";
      } catch(e) { if(file.files[0]===f) note.textContent=e.message; }
    };
    label.append(file);
    box.append(label,note);
  }
  return box;
}
