import {test} from "node:test";
import assert from "node:assert/strict";
import {gunzipSync} from "node:zlib";
import {languages,listingDescription,listingLanguage,packageCitation,citationBlock,readCitation} from "../src/programSource.js";
import {makePackage} from "../src/sponsor.js";
import {readTar,checkPackage} from "../src/pkg.js";
import {checkStatementFiles} from "../src/verify.js";
import {DEV_FREE} from "../src/devnet.js";
import {FIRST} from "../src/firstVault.js";

const c={language:"Rattle",repo:"https://github.com/example/kit",commit:"a".repeat(40),path:"lib/main.rt",sha256:"b".repeat(64)};
const make=async(citation,release=null)=>{
  const blob=await makePackage(FIRST.programId,"Claim","Assumptions","-- def Bounty.Target : Prop\n",release,{citation});
  return checkPackage(readTar(gunzipSync(Buffer.from(await blob.arrayBuffer()))));
};
test("language labels remain searchable public descriptions without truncation",()=>{
  for(const language of languages) {
    const text=listingDescription(language,"Title");
    assert.equal(listingLanguage(text),language);
    assert.equal(listingDescription(language,text),text);
  }
  assert.equal(listingLanguage("Probably written in Rattle."),"");
  assert.equal(listingDescription("","old text"),"old text");
  assert.throws(()=>listingDescription("Lean","Written in Rust. claim"));
  assert.throws(()=>listingDescription("C++","x".repeat(280)));
});
test("legacy packages stay unchanged and new citations bind exact statement bytes",async()=>{
  const old=await make();
  assert.equal(new TextDecoder().decode(old.files.find(f=>f.path==="README.md").data),"# Claim\n\nAssumptions\n");
  assert.equal(packageCitation(old),null);
  assert.equal(old.meta.verify,null);
  for(const network of [null,DEV_FREE]){
    const pkg=await make(c,network);
    assert.equal(pkg.buildHash,null);
    assert.deepEqual(packageCitation(pkg),c);
    assert.notEqual(pkg.statementHash,old.statementHash);
    for(const patch of [{language:"Lean"},{sha256:"a".repeat(64)},{path:"other.rt"},{commit:"c".repeat(40)}])
      assert.notEqual((await make({...c,...patch},network)).statementHash,pkg.statementHash);
    const files=pkg.files.map(f=>({path:f.path,sha256:f.sha256,text:new TextDecoder().decode(f.data)}));
    assert(checkStatementFiles(files,pkg).ok);
    files.find(f=>f.path==="README.md").text+="changed";
    assert(!checkStatementFiles(files,pkg).ok);
  }
});
test("ambiguous citations cannot create links or language badges",()=>{
  for(const patch of [{repo:"https://github.com/e/p?token=123"},{repo:"https://example.com/repo/kit"},
    {repo:"https://github.com@example.com/e/p"},{repo:"https://github.com/../x"},
    {commit:"main"},{commit:""},{language:"<script>"},{path:"../../x"},{path:"/x"},{path:"x?y"},{sha256:"xyz"}])
    assert.throws(()=>citationBlock({...c,...patch}));
  const text="# Test\n\n"+citationBlock(c), meta={verify:{repo:c.repo,commit:c.commit}};
  assert.deepEqual(readCitation(text,meta),c);
  assert.equal(readCitation(text,{verify:{...meta.verify,repo:"https://github.com/else/where"}}),null);
  assert.equal(readCitation(text+text,meta),null);
  assert.equal(readCitation(text.replace("Rattle","<script>"),meta),null);
  assert.equal(readCitation(text.replace("Rattle","Rattle\",\"url\":\"https://example.com"),meta),null);
});
