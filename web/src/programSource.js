// Author-supplied context. The statement manifest binds this to the proof
// without changing the checker's file types or evidence level.
export const languages = ["Rattle","Lean","Rust","C","C++","Zig","Assembly","Other"];
export const options = languages.map(lang=>"<option>"+lang+"</option>").join("");
export function listingLanguage(description) {
  return languages.find(lang=>description==="Written in "+lang+"." ||
    (typeof description==="string" && description.startsWith("Written in "+lang+". "))) || "";
}
export function listingDescription(language,description) {
  if (!language) return description;
  const text=description.trim(), prefix="Written in "+language+".";
  const body=listingLanguage(text)===language ? text.slice(prefix.length).trim() : text;
  if (!languages.includes(language) || listingLanguage(body)) throw Error("Use one program language in your description.");
  const full=(prefix+" "+body).trim();
  if (full.length>280) throw Error("Shorten the description to "+(279-prefix.length)+" characters to include the language.");
  return full;
}

const header = "## Program source (author supplied)\n\n```json\n";
const pathOK = path => typeof path==="string" && path.length<=240 &&
  path.split("/").every(component=>/^[a-zA-Z0-9_][a-zA-Z0-9._+-]*$/.test(component));
function validate(c) {
  if (!c || !languages.includes(c.language)) throw Error("Choose the program language to add a source reference.");
  if (c.repo!==undefined || c.commit!==undefined) {
    if (typeof c.repo!=="string" ||
      !/^https:\/\/(?:github\.com|gitlab\.com|codeberg\.org)\/[a-zA-Z0-9_.+-]+(?:\/[a-zA-Z0-9_.+-]+)+$/.test(c.repo) ||
      !pathOK(c.repo.slice(8)))
      throw Error("Use a public GitHub, GitLab or Codeberg repository URL without a branch, query or credentials.");
    if (typeof c.commit!=="string" || !/^[a-f0-9]{40}$/.test(c.commit))
      throw Error("Pin the repository to its full 40-character Git commit.");
  }
  if (c.path!==undefined && !pathOK(c.path)) throw Error("Give the source path relative to the repository, such as src/lib.rt.");
  if (c.sha256!==undefined && (!c.path || typeof c.sha256!=="string" || !/^[a-f0-9]{64}$/.test(c.sha256)))
    throw Error("Provide the source path and a 64-character SHA-256 of the file.");
  return {language:c.language,repo:c.repo,commit:c.commit,path:c.path,sha256:c.sha256};
}
export function citationBlock(source) {
  return header+JSON.stringify(validate(source),null,2)+"\n```\n";
}

// Strict round trip. Unknown or malformed metadata never blocks old receipts.
export function readCitation(readme,meta) {
  if (typeof readme!=="string" || readme.length>1000000) return null;
  const start=readme.indexOf("\n\n"+header);
  if (start<0 || readme.length-start>1200) return null;
  const section=readme.slice(start+2);
  try {
    const c=validate(JSON.parse(section.slice(header.length,-5)));
    if (section!==citationBlock(c) || c.repo!==meta?.verify?.repo || c.commit!==meta?.verify?.commit) return null;
    return c;
  } catch { return null; }
}
export function packageCitation(pkg) {
  const file = pkg.files.find(f=>f.path==="README.md");
  return readCitation(file?.data instanceof Uint8Array ? new TextDecoder().decode(file.data) : file?.text,pkg.meta);
}
export function citationText(c) {
  if (!c) return "";
  return ["Author-supplied program language · "+c.language,
    c.repo && c.repo+" @ "+c.commit,c.path,c.sha256 && "Source SHA-256 · "+c.sha256,
    "The checker verifies a Lean claim. Source correspondence is a separate question."].filter(Boolean).join("\n");
}
export function languageHint(lang) {
  if(lang==="Rattle") return "Model the .rt function in Lean 4. Spell out integer widths, overflow and rejection cases. The hosted checker cannot run Rattle or AnTT proofs.";
  if(lang==="Lean") return "Reuse the relevant Lean definitions in Bounty.lean. Document any changes from the original and which assumptions are needed.";
  if(lang==="Rust") return "Model the Rust or Anchor instruction in Lean 4. State how checked arithmetic, account constraints and errors map to the model.";
  return "The program can use any language. The hosted checker reads the claim and proof in Lean 4.";
}
