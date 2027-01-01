// Offline UI fixtures. These cases exercise display boundaries independently
// of the server that collects and reconciles the transaction history.
import test from "node:test";
import assert from "node:assert/strict";
import {b58encode} from "../src/market.js";
import {agentReview} from "../src/presaleVerification.js";
import {activityReport} from "../src/walletActivityPanel.js";
import {timingSummary,timingPanel,noticePreview} from "../src/launchTiming.js";
import {ANNOUNCED} from "../src/launch.js";

const key=(n,size=32)=>b58encode(new Uint8Array(size).fill(n));
const mint=key(2), launcher=key(3), program=key(4), presale=key(5), wallet=key(6), sig=key(9,64);
const now=Date.parse("2027-01-01T15:00:00Z");
const sale={cluster:"mainnet-beta",address:presale,program,now:200000,
  l:{mint,launcher,state:ANNOUNCED,terms:{fill:1},announced:100000,start:186400,end:272800,
    raised:4n,hard:4n,scheduled:true}};
const sample=()=>({
  cluster:"mainnet-beta",presale,program,mint,launcher,observed_at:new Date(now).toISOString(),read_only:true,slot:500,
  history:{status:"reconciled",wallets:2,first_deposit_at:null,fill_seconds:192,top_1_bps:6500,
    largest:[{wallet,bps:3500,first:{signature:sig}}],top_5_bps:10000,top_10_bps:10000,creator_bps:null,first_5m_bps:10000},
  links:{wallets_checked:1,wallets_total:2,groups:[{source:launcher,kind:"creator",wallets:[wallet],combined_bps:3500,
    transfers:[{signature:sig,from:launcher,to:wallet,lamports:"10",deposit_lamports:"1000000000"}]}]},
  holders:{status:"sample",mint,slot:502,accounts:4,largest_owner_bps:7000,
    owners:[{owner:key(7),roles:["pool_vault"],bps:7000},{owner:launcher,roles:["creator"],bps:350}]},
  maps:{bubblemaps:"https://v2.bubblemaps.io/map?address="+mint+"&chain=solana"}
});
const html=(raw,r=sale)=>activityReport(raw,r,a=>a,now);

test("notice is independent of opening mode and the contribution interval",()=>{
  const l={...sale.l,instant:true};
  assert.equal(timingSummary(l,sale.now).notice,"24h notice");
  l.start=l.announced;
  assert.equal(timingSummary(l,sale.now).notice,"No advance notice");
  assert.equal(timingSummary({...l,announced:null},sale.now).notice,"Notice unknown");
  assert.match(timingPanel(l,sale.now,true,String),/First come.*Deposits stop when full/);
  assert.doesNotMatch(timingPanel(l,sale.now,false,String),/lvActivity/);
  assert.match(noticePreview({start:200000,end:286400},27200,true),/48h.+24h scheduled/s);
  assert.match(noticePreview({immediate:true,start:0,end:86400},4000,false),/No advance notice/);
  assert.doesNotMatch(agentReview({...sale,cluster:"devnet"}),/investigate_launch_activity/);
  assert.match(agentReview(sale),/investigate_launch_activity/);
});
test("wallet links give a source, sampling scope and an exact transfer, not identity",()=>{
  const text=html(sample());
  for(const term of ["3m 12s","1 of 2","Creator → 1 wallet · 35%",launcher,wallet,sig,"0.00000001 SOL",
    "cannot establish","Deposited 1 SOL","cover fees","Pool vault","slot 502","Bubblemaps","InsightX"])assert(text.includes(term),term);
  const pro={...sale,l:{...sale.l,terms:{fill:0}}};
  assert.doesNotMatch(html(sample(),pro),/Time to fill/);
  assert.match(text,/Largest contributors/);
  const small=sample();
  small.history.creator_bps=0;
  assert.match(html(small),/lt;0.01%/);
});
test("issuance reports distinguish pre-existing tokens from the final announcement escrow",()=>{
  const s=sample();
  s.issuance={status:"matched",decimals:6,before_announcement_tx:"1000000000000",minted:"1000000000003",burned:"3",
    escrow_after_announcement_tx:"1000000000000",allocated:"1000000000000",initialized:{signature:sig},announcement:{signature:sig}};
  assert.match(html(s),/Tokens existed before/);
  assert.match(html(s),/1,000,000\.000003/);
  s.issuance.status="mismatch";
  assert.match(html(s),/escrow differed/);
  s.issuance.minted="<img>";
  assert.throws(()=>html(s));
  s.issuance.status="unknown";
  assert.match(html(s),/Issuance history could not/);
});
test("partial history, unknown holders and an unsupported map URL stay qualified",()=>{
  const s=sample();
  s.history.status="partial";
  s.holders={status:"unknown",largest_owner_bps:null,accounts:0};
  s.maps.bubblemaps="javascript:alert(0)";
  const text=html(s);
  assert.match(text,/Partial deposit history/);
  assert.match(text,/Holder concentration could not/);
  assert.doesNotMatch(text,/Time to fill|3m 12s|35%|6500|65%|javascript:|Bubblemaps/);
});
test("cross-sale, stale or unsafe transfer evidence fails closed",()=>{
  for(const update of [{presale:mint},{launcher:mint},{mint:presale},{program:mint},{cluster:"devnet"},
    {read_only:false},{slot:0},{observed_at:new Date(now-181000).toISOString()}]) {
    assert.throws(()=>html({...sample(),...update}));
  }
  for(const update of [{to:presale},{from:mint},{signature:"<svg>"},{lamports:"-1"}]){
    const s=sample();
    Object.assign(s.links.groups[0].transfers[0],update);
    assert.throws(()=>html(s));
  }
});


test("sender-side matching shows the total recipients separately from transfer examples",()=>{
  const s=sample();
  s.links.wallets_checked=0;
  s.links.sources_checked=3;
  s.links.wallets_total=s.history.wallets=64;
  const g=s.links.groups[0];
  g.recipients=62;
  g.batch_transfers=true;
  const result=html(s);
  assert.match(result,/0 of 64 contributors/);
  assert.match(result,/3 senders.*all contributors/);
  assert.match(result,/Creator → 62 wallets/);
  assert.match(result,/example transfers for 62 recipients/);
  assert.match(result,/One transaction/);
  g.recipients=65;
  assert.throws(()=>html(s));
});
