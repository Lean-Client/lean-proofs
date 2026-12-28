// Public account fixtures only. Run with node --test test/launchEvidence.mjs.
import test from "node:test";
import assert from "node:assert/strict";
import {ANNOUNCED,FINALIZED,LOADER_UPG,programData} from "../src/launch.js";
import {CLOCK,CPMM,AMM_V2,DLMM,NATIVE_AMM} from "../src/launchverify.js";
import {PUMP,PUMP_ID} from "../src/pump.js";
import {agentReview,liquidityState,verificationSummary,venueChecks,venuesFor} from "../src/presaleVerification.js";
import {key} from "../src/market.js";

const pin={frozen:true,match:true,authority:null,loader:"upgradeable"};
const source={status:"Source scope.",assumptions:"Assumptions.",limits:"Limits.",revision:"ace000123"};
const example=()=>({
  address:"sale",cluster:"mainnet-beta",program:"launch",facts:pin,now:90,
  l:{venue:CPMM,state:ANNOUNCED,terms:{lpLock:0},mint:"publicMint",launcher:"creator",
     raw:{lpDone:false},end:100,deadline:200,soft:1n,raised:0n},
  mint:{mintAuthority:null,freezeAuthority:null},verified:{F1:{}}
});

test("announced lock, pending CPMM steps, unlocked rights and failed sale are distinct",()=>{
  const r=example(),l=r.l;
  assert.equal(verificationSummary(r).liquidity.headline,"Lock at launch");
  assert.equal(liquidityState(l,101)[1],"No pool opened");
  l.terms.lpLock=1;
  assert.equal(liquidityState(l,90)[1],"Unlocked at launch");
  l.state=FINALIZED;
  assert.equal(liquidityState(l,101)[1],"Transfer pending");
  l.raw.lpDone=true;
  assert.equal(liquidityState(l)[1],"Unlocked");
  l.terms.lpLock=999;
  assert.equal(liquidityState(l)[1],"Unknown");
});

test("source statements and signed counts require frozen matching code",()=>{
  const r=example();
  assert.match(verificationSummary(r,source).proofs.sub,/Source only · ace0001/);
  for(const f of [{...pin,authority:"issuer"},{...pin,match:false},{...pin,problem:"unavailable"},null,{...pin,frozen:false}]){
    const data=verificationSummary({...r,facts:f},source);
    assert.equal(data.proofs.receipts,0);
    assert.equal(data.proofs.headline,"No source match");
    assert.doesNotMatch(data.proofs.rows[0][3],/Source scope/);
  }
  r.l.venue=DLMM;
  assert.equal(verificationSummary(r,source).proofs.headline,"Bin and price arithmetic");
  r.l.extendedQuote=true;
  assert.equal(verificationSummary(r,source).proofs.headline,"Mint, credit and hook rules");
  r.l.protocol={hash:"a",program:"other"};
  r.proto={frozen:true,hash:"b"};
  const status=verificationSummary(r,source).upgrades.rows[1];
  assert.equal(status[2],"Hash differs");
  assert.equal(verificationSummary(r,source).upgrades.tone,"bad");
  assert.match(agentReview(r),/receiving protocol other/);
});

test("Token-2022 controls surface even when minting and freeze are revoked",()=>{
  const r=example();
  assert.equal(verificationSummary(r).token.tone,"good");
  r.mint.program="2022";
  assert.equal(verificationSummary(r).token.tone,"warn");
  r.creatorMint={extensions:[1,12,14,101],transferFee:{authority:"fee"},permanentDelegate:"delegate",transferHook:"hook",transferHookAuthority:"hook-owner"};
  const token=verificationSummary(r).token;
  assert.equal(token.tone,"bad");
  assert.match(token.sub,/Permanent delegate.*Transfer hook.*Transfer fee.*Other extensions/);
  assert.equal(token.rows[2][5],"delegate");
  assert.equal(token.rows[3][6],"hook");
  r.mint.freezeAuthority="usable";
  assert.match(verificationSummary(r).token.sub,/Can freeze accounts/);
});

test("Pump and devnet prompts use the proper read-only tool and cluster",()=>{
  const r=example();
  r.l.venue=PUMP;
  assert.equal(venuesFor(r.l,r.cluster)[0].address,PUMP_ID);
  const data=verificationSummary(r,source);
  assert.equal(data.token.headline,"Pending settlement");
  assert.equal(data.liquidity.sub,"No launch LP");
  assert.equal(data.proofs.headline,"Purchase math and payouts");
  assert.match(agentReview(r),/review_fair_launch {"presale":"sale"}.+publicMint.+creator.+Pump.fun.+Stop before any transaction/);
  r.cluster="devnet";
  assert.match(agentReview(r),/check_presale {"presale":"sale","cluster":"devnet"}/);
  assert.doesNotMatch(agentReview(r),/mainnet/);
});

function header(program,authority){
  const a=Buffer.alloc(36),b=Buffer.alloc(45);
  a.writeUInt32LE(2);a.set(programData(program).toBytes(),4);b.writeUInt32LE(3);
  if(authority){b[12]=1;b.set(key(authority),13);}
  return [{owner:String(LOADER_UPG),executable:true,data:a},{owner:String(LOADER_UPG),executable:false,data:b}];
}
test("finalized headers bind every program to its own ProgramData and reject stale or partial observations",async()=>{
  const venues=venuesFor(example().l,"mainnet-beta");
  assert.equal(venues.length,2);
  const clock={owner:"Sysvar1111111111111111111111111111111111111",data:Buffer.alloc(40)};
  clock.data.writeBigInt64LE(BigInt(Math.floor(Date.now()/1000)),32);
  const accounts=[clock,...header(venues[0].address),...header(venues[1].address,NATIVE_AMM)];
  let keys=[];
  const read={programHeader:async batch=>{keys=batch;return accounts;}};
  const result=await venueChecks(read,venues);
  assert.deepEqual(keys,[CLOCK,...venues.flatMap(v=>[v.address,String(programData(v.address))])]);
  assert.equal(result[0].frozen,true);
  assert.equal(result[1].frozen,false);
  assert.equal(result[1].authority,NATIVE_AMM);
  accounts[1].data[6]^=1;
  accounts[4].data[12]=2;
  assert.deepEqual((await venueChecks(read,venues)).map(v=>v.frozen),[null,null]);
  accounts[1].data[6]^=1;
  clock.data.writeBigInt64LE(1n,32);
  assert.equal((await venueChecks(read,venues))[0].frozen,null);
  assert.equal((await venueChecks({},venues))[0].frozen,null);
  assert.equal((await venueChecks({programHeader:async()=>{throw Error("offline");}},venues))[0].frozen,null);
  assert.equal(venuesFor({venue:AMM_V2},"mainnet-beta")[0].address,NATIVE_AMM);
});
