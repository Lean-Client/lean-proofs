import test from "node:test";
import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {ANNOUNCED, FINALIZED, RECLAIMED, LOADER_UPG} from "../src/launch.js";
import {DAMM, CPMM, checkProtocol, view} from "../src/launchverify.js";
import {PublicKey} from "@solana/web3.js";
import {handoverChecks, handoverHtml, protocolMint} from "../src/protocolHandover.js";
import {verificationSummary} from "../src/presaleVerification.js";

const hash="cd".repeat(32);
const fixture=()=>{
  const protocol={program:"program",hash,destination:"destination",seed:new Uint8Array(),destBump:253};
  const l={mintMode:1,protocol,venue:DAMM,state:ANNOUNCED,lpToProtocol:true,terms:{lpLock:1},
    soft:10n,raised:8n,end:110,deadline:130,poolBps:9500n,decimals:0,quoteDecimals:0,
    tProtocol:400000n,tPresale:350000n,tPool:250000n,tTeam:0n};
  l.raw={...l};
  return {l,auth:"escrow",name:{symbol:"TOKEN"},now:100,cluster:"mainnet-beta",
    proto:{frozen:true,authority:null,hash},mint:{mintAuthority:"escrow",freezeAuthority:null}};
};
const finalize=r=>{
  for(const record of [r.l,r.l.raw]) Object.assign(record,{state:FINALIZED,used:100n,raised:120n});
  r.mint.mintAuthority=r.l.protocol.destination;
};
const html=(r,build="unverified")=>handoverHtml(r,build,{
  esc:value=>String(value).replaceAll("<","&lt;"),fmt:n=>String(n),pct:(n,d)=>String(100n*n/d)+"%",
  qsym:()=>"SOL",acct:key=>key,dirLink:()=>"directory"
});

test("an announced handover is a condition, not current control or a verified source build",()=>{
  const r=fixture(), out=html(r);
  assert.match(out,/data-state="normal">/);
  assert.match(out,/Matches pinned deployment/);
  assert.match(out,/Unverified build/);
  assert.match(out,/400000 TOKEN \(40%\)/);
  assert.match(out,/0% of accepted SOL/);
  assert.match(out,/Pending protocol handover/);
  assert.match(out,/Protocol-managed \(unlocked\)/);
  const v=verificationSummary(r);
  assert.equal(v.token.headline,"Pending protocol handover");
  assert.equal(v.token.tone,"warn");
  assert.equal(v.liquidity.headline,"Protocol-managed");
  assert.equal(v.upgrades.rows[1][2],"Frozen · hash matches");
  r.name.symbol="<unsafe>";
  r.l.protocol.seed=new TextEncoder().encode("<seed>");
  assert.doesNotMatch(html(r),/<unsafe>|<seed>/);
});

test("mint changes depend on the observed authority, separately from the announced terms",()=>{
  const r=fixture();
  r.mint.mintAuthority="unexpected";
  assert.equal(protocolMint(r)[0],"bad");
  assert.match(html(r),/data-state="failed" open/);
  r.mint.mintAuthority=null;
  assert.equal(protocolMint(r)[0],"bad","the launch cannot hand over a revoked authority");
  finalize(r);
  assert.equal(protocolMint(r)[1],"Protocol-controlled");
  assert.match(html(r),/Funds transferred<\/dt><dd data-tone="plain">0 SOL/);
  r.mint.mintAuthority="unrelated";
  assert.equal(protocolMint(r)[1],"Authority changed");
  r.mint.mintAuthority=null;
  assert.equal(protocolMint(r)[1],"Revoked");
  assert.match(html(r),/Mint revoked/);
  assert.equal(verificationSummary(r).token.headline,"Minting revoked");
  r.l.mintMode=0;
  r.mint.mintAuthority="destination";
  assert.equal(protocolMint(r)[0],"bad");
  r.l.mintMode=2;
  r.mint.mintAuthority="creator";
  assert.equal(protocolMint(r)[1],"Authority retained");
  delete r.mint;
  assert.equal(protocolMint(r)[1],"Unknown");
  assert.match(html(r),/Checks incomplete/);
});

test("refunds and cancellation never report a transfer or a pool",()=>{
  const r=fixture();
  for(const patch of [{now:111},{now:99,state:RECLAIMED},{now:131,raised:12n}]){
    Object.assign(r.l,{state:ANNOUNCED},patch);
    r.now=patch.now;
    const view=html(r);
    assert.match(view,/No pool opened/);
    assert.match(view,/None transferred/);
    assert.doesNotMatch(view,/Pending protocol handover|Protocol-managed|400000 TOKEN/);
  }
});

test("LP rights preserve the CPMM second step, burn, locked positions and unlocked wallets",()=>{
  const r=fixture();
  r.l.venue=CPMM;
  finalize(r);
  assert.match(html(r),/Transfer pending/);
  assert.equal(verificationSummary(r).liquidity.headline,"Transfer pending");
  assert.doesNotMatch(html(r),/received LP withdrawal rights/);
  r.l.terms.lpLock=0;
  assert.match(html(r),/Lock pending/);
  r.l.raw.lpDone=true;
  assert.match(html(r),/protocol fee rights/);
  r.l.lpToProtocol=false;
  r.l.terms.lpLock=2;
  assert.match(html(r),/Burn recorded/);
  r.l.terms.lpLock=1;
  assert.match(html(r),/Unlocked to a wallet/);
  assert.equal(verificationSummary(r).liquidity.tone,"bad");
});

test("independent verification does not clear mismatches or turn an unavailable read red",()=>{
  const r=fixture();
  assert.match(html(r,"verified"),/Build verified/);
  assert.match(html(r,"mismatch"),/data-state="failed" open/);
  assert.match(html(r,"unavailable"),/Build unavailable/);
  r.proto.hash="ef".repeat(32);
  assert.match(html(r,"verified"),/Hash differs/);
  assert.equal(handoverChecks(r).hash[0],"bad");
  r.proto={hash,frozen:false,authority:"owner"};
  assert.equal(handoverChecks(r).upgrade[1],"Upgradeable");
  assert.match(html(r),/data-state="failed" open/);
  r.proto={problem:"wrong owner"};
  assert.match(html(r),/Program check failed/);
  r.proto={unavailable:true};
  assert.match(html(r),/data-state="unknown"/);
  assert.doesNotMatch(html(r),/Hash differs|Matches pinned deployment|Upgradeable/);
});

test("launch digest includes padding and only the optional registry digest strips it",async()=>{
  const program="11111111111111111111111111111111";
  const header=new Uint8Array(36); header[0]=2; header[4]=1;
  const digest=data=>createHash("sha256").update(data).digest("hex");
  const bytes=Uint8Array.of(2,0,3,4);
  for(const padding of [0,6]){
    const data=new Uint8Array(45+bytes.length+padding);
    data[0]=3; data.set(bytes,45);
    const read=async ([address])=>[{owner:String(LOADER_UPG),executable:address===program,data:address===program?header:data}];
    const pin=await checkProtocol({read,program});
    const both=await checkProtocol({read,program,withBuildHash:true});
    assert.equal(pin.hash,digest(data.subarray(45)));
    assert.equal(pin.solanaVerifyHash,undefined);
    assert.deepEqual(both,{...pin,solanaVerifyHash:digest(bytes)});
  }
});

test("a recorded address must be derived under the named program to describe LP rights as program-managed",()=>{
  const r=fixture(), program=PublicKey.default, seed=new TextEncoder().encode("mint");
  const [destination,destBump]=PublicKey.findProgramAddressSync([seed],program);
  const raw={...r.l.raw,protocol:{program,destination,destBump,seed,hash:new Uint8Array(32)},
    terms:{lpDest:destination,lpLock:1}};
  assert.equal(view(raw).lpToProtocol,true);
  raw.protocol.destination=raw.terms.lpDest=program;
  r.l=view(raw);
  assert.equal(r.l.lpToProtocol,false);
  assert.equal(r.l.invalidProtocolDestination,true);
  assert.match(html(r),/Invalid destination/);
  assert.doesNotMatch(html(r),/Protocol-managed/);
});
