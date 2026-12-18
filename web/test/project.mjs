import assert from "node:assert/strict";
import { publicLink, assetUrls, projectRef, projectUri, displayFields, readProject, verifyMetadata, hydrateBadges } from "../src/project.js";
import { emptyProject, fields, projectProblem } from "../src/projectForm.js";
import { encodeProfile, decodeLaunch } from "../src/launch.js";
import { namedMint } from "../../server/test/launchworld.mjs";
import { selfName } from "../src/launchverify.js";
import { METAPLEX, metaplexName } from "../src/launchmint.js";
import * as M from "../src/market.js";
import { addr } from "../../server/test/world.mjs";
const cid="baf"+"a".repeat(56), v0="Qm"+"A".repeat(44);
const uri="https://gateway.pinata.cloud/ipfs/"+cid;
const volume="https://lean-amm-api-production.up.railway.app/m/dc0123456789abde.json";
for(const value of ["",null,"javascript:a","data:text/html,test","http://example.org/a","//example.org",
 "https://user@website.org/","https://localhost/a","https://127.0.0.1/","https://[::1]/","https://a.local/",
 "https://host.internal","https://a.co:123/","https://x.com/\u202etest","https://a.com/?access_token=x"]) {
  assert.equal(publicLink(value),"");
  assert.deepEqual(assetUrls(value),[]);
}
assert.deepEqual(assetUrls("ipfs://"+cid+"/../asset"),[]);
assert.deepEqual(assetUrls("ipfs://"+cid+"/%2e%2e/asset"),[]);
assert.equal(assetUrls("ipfs://ipfs/"+cid)[0],uri);
assert.equal(assetUrls("ipfs://"+v0+"/image.png").length,3);
assert.equal(assetUrls("ar://"+"b".repeat(43))[0],"https://arweave.net/"+"b".repeat(43));
assert.equal(assetUrls("./image.jpg","https://public.org/token/meta.json")[0],"https://public.org/token/image.jpg");
assert.equal(publicLink("https://x.com/user","twitter"),"https://x.com/user");
assert.equal(publicLink("https://x.com.example.com/user","twitter"),"");
assert.equal(publicLink("https://x.com/user","telegram"),"");
const p={...emptyProject(),website:"example.org",twitter:"@proofs",telegram:"LeanClub",description:" One \n two "};
assert.equal(projectProblem(p),"");
assert.deepEqual(fields(p),{website:"https://example.org",twitter:"https://x.com/proofs",telegram:"https://t.me/LeanClub",description:"One \n two",image:""});
assert(projectProblem({...p,description:"a".repeat(501)}));
assert(projectProblem(p,uri));
assert(projectProblem({...p,website:"http://example.org"}));
const media=displayFields({description:"a\u202eb",extensions:{twitter:"https://x.com/test"},properties:{files:[{type:"image/png",uri:"art.png"}]}},"https://example.org/meta");
assert.equal(media.urls[0],"https://example.org/art.png");
assert.equal(media.description,"ab");
assert.equal(media.twitter,"https://x.com/test");
assert.throws(()=>projectRef("https://example.org/metadata.json",true));
for(const [href,rest] of [[uri,cid],["https://gateway.pinata.cloud/ipfs/"+v0,v0],[volume,"m/dc0123456789abde"]]) {
  for(const art of [true,false]){
    const ref=projectRef(href,art);
    assert.equal(ref,(art?"LLP1:":"LLD1:")+rest);
    assert.equal(projectUri(ref),href===volume?href:"ipfs://"+rest);
    const tag=Buffer.from(encodeProfile(ref));
    assert.equal(tag.length,64);
    const launch=Buffer.alloc(744);
    launch.write("LLAUNCH1"); tag.copy(launch,504,0,32);tag.copy(launch,568,32);
    assert.equal(decodeLaunch(launch,addr("test")).projectRef,ref);
    launch[472]=1;
    assert.equal(decodeLaunch(launch,addr("test")).projectRef,null);
  }
}
assert.throws(()=>encodeProfile("LLP1:https://bad.invalid"));
const mint=addr("mint"), other=addr("other");
const d=Buffer.from(namedMint({name:"Token",symbol:"ICON",decimals:6,supply:1n,mint}));
assert.equal(selfName(d,mint).symbol,"ICON");
assert.equal(selfName(d,other),null);
const str=s=>{const b=Buffer.alloc(4);b.writeUInt32LE(Buffer.byteLength(s));return Buffer.concat([b,Buffer.from(s)]);};
const meta=Buffer.concat([Buffer.of(4),Buffer.alloc(32),M.key(mint),str("Token\0\0"),str("ICON\0"),str(uri+"\0".repeat(12))]);
assert.equal(metaplexName({owner:METAPLEX,data:meta},mint).uri,uri);
assert.equal(metaplexName({owner:METAPLEX,data:meta},other),null);
assert.equal(metaplexName({owner:M.SYSTEM,data:meta},mint),null);
assert.equal(metaplexName({owner:METAPLEX,data:meta.subarray(0,-50)},mint),null);
let calls=0;
const request = async (url, opts) => {
  calls++;
  assert.equal(opts.credentials,"omit");
  assert.equal(opts.referrerPolicy,"no-referrer");
  return calls===1 ? Response.json({}, {status:503}) : Response.json({description:"sample",image:"ipfs://"+v0});
};
const info=await readProject(uri,{request});
assert.equal(info.urls.length,3); assert.equal(calls,2);
assert.deepEqual(await readProject(uri,{request}),info);
assert.equal(calls,2);
await assert.rejects(verifyMetadata("https://example.org/image.png"),/image link/);
for(const txt of ["{","[]",JSON.stringify({description:"z".repeat(262144)})])
 await assert.rejects(readProject("https://example.org/meta",{fresh:true,request:async()=>new Response(txt)}));
console.log("Project metadata passed gateway failover, profiles, URI normalization, caching, public links, mint binding, data limits and invalid files.");

// Newly pinned JSON can be reconstructed only if it matches the CID, and
// the separately published artwork must still open.
import {projectDocument,rawId,publicRead} from "../src/projectUpload.js";
import {publishProject} from "../src/projectForm.js";
{
  const image="https://gateway.pinata.cloud/ipfs/"+await rawId(Buffer.from("art"));
  const draft={...emptyProject(),image:"data:image/png;base64,YXJ0",description:"Verifiable planets"};
  const body={...fields(draft),name:"Orbit",symbol:"ORB"};
  const doc=projectDocument(body,image,"image/png");
  const id=await rawId(Buffer.from(JSON.stringify(doc)));
  const link="https://gateway.pinata.cloud/ipfs/"+id;
  const backup=publicRead(image.split("/").pop());
  let posts=0, approvals=0, loaded=false;
  const mock=async (url,init)=>{
    if(init.method==="POST"){posts++;return Response.json({uri:link,image});}
    return new Response("rate limited",{status:429});
  };
  const approve=async()=>{approvals++;return {};};
  const run=()=>publishProject(draft,"Orbit","ORB",approve,()=>true,mock);
  globalThis.location={origin:"https://leanclient.app"};
  globalThis.Image=class{
    set src(value){this.naturalWidth=this.naturalHeight=1;queueMicrotask(()=>loaded&&value===backup?this.onload():this.onerror());}
    removeAttribute(){}
  };
  try {
    await assert.rejects(run(),/image could not be opened/);
    loaded=true;
    const file=await run();
    assert.equal(file.uri,link);assert(file.byContentId);
    assert.equal(approvals,1);assert.equal(posts,1);
    draft.description="Changed";
    await assert.rejects(run(),/gateways/);
  } finally {delete globalThis.Image;delete globalThis.location;}
}

// Card artwork can use our verified raw CID mirror immediately. Exercise
// hydration without the network, including the normal path for creators.
{
  const original = globalThis.fetch;
  const requests = [], images = [];
  const [a,b,c,d,art] = await Promise.all(["a","b","c","d","artwork"].map(x => rawId(Buffer.from(x))));
  const gateway = id => assetUrls("ipfs://" + id)[0];
  let failMirror = false;
  globalThis.fetch = async (url,opts) => {
    requests.push(url);
    assert.equal(opts.credentials,"omit");
    assert.equal(opts.referrerPolicy,"no-referrer");
    if (failMirror && url === publicRead(d)) return new Response(null,{status:429});
    return Response.json({image:gateway(art)});
  };
  globalThis.Image = class {
    set src(url) {
      images.push(url);
      this.naturalWidth=this.naturalHeight=32;
      queueMicrotask(() => failMirror && url === publicRead(art) ? this.onerror() : this.onload());
    }
    removeAttribute() {}
  };
  const paint = async uris => {
    requests.length = images.length = 0;
    const cards = uris.map(tokenUri => ({
      isConnected:true, dataset:{tokenUri}, classList:{contains:()=>false},
      closest:selector => selector === "#lResults", replaceChildren(image) { this.image = image; }
    }));
    hydrateBadges({querySelectorAll:()=>cards});
    await new Promise(resolve=>setImmediate(resolve));
    assert(cards.every(card=>card.image));
    for (const card of cards) card.isConnected=false;
  };
  try {
    await paint([gateway(a),"ipfs://"+b,gateway(c)]);
    // Node has no IntersectionObserver, so the fallback queue processes
    // these three badges in reverse order.
    assert.deepEqual(requests,[publicRead(c),publicRead(b),gateway(a)]);
    assert.deepEqual(images.sort(),[publicRead(art),publicRead(art),gateway(art)].sort());
    failMirror=true;
    await paint([gateway(d)]);
    assert.deepEqual(requests,[publicRead(d),gateway(d)]);
    assert.deepEqual(images,[publicRead(art),gateway(art)]);
    const custom = "https://example.org/file?cid=" + d;
    await paint([custom]);
    assert.deepEqual(requests,[custom]);
    requests.length = images.length = 0;
    await verifyMetadata(gateway(a),{requireImage:true});
    assert.deepEqual(requests,[gateway(a)]);
    assert.deepEqual(images,[gateway(art)]);
  } finally {globalThis.fetch=original;delete globalThis.Image;}
}
