// Offline. Amounts are integers in SOL lamports or six-decimal token units.
import test from "node:test";
import assert from "node:assert/strict";
import { emptyProject } from "../src/projectForm.js";
import { PUMP, pumpQuote } from "../src/pump.js";
import { pumpDefaults, pumpPlan } from "../src/pumpUI.js";
import { personalOutcomes } from "../src/presaleTools.js";

const SOL=1000000000n;
const params={virtualTokens:1073000000000000n,realTokens:793100000000000n,supply:1000000000000000n,
  virtualSol:30n*SOL,protocolBps:195n,creatorBps:30n,maxGross:91492610144n};
const now=1800000000;
const stamp=s=>new Date((now+s)*1000).toISOString();
const draft={venue:PUMP,quote:0,immediate:true,instantHours:"24",fill:0,capMode:"auto",walletCapPct:"2",walletCap:"",
  tm:{name:"Example",symbol:"EX",uri:"",mode:"new"},newProject:{...emptyProject(),description:"Example"},
  soft:"1",hard:"91.492610144",pumpParams:params};
const quoteInput=s=>/^\d+(\.\d{0,9})?$/.test(s)?BigInt(s.split(".")[0])*SOL+BigInt((s.split(".")[1]||"").padEnd(9,"0")):null;
const plan=(changes={},opts={})=>pumpPlan({...draft,...changes},{quoteInput,fmt:String,now,wallet:"fixture",release:"fixture",...opts});

test("Pump.fun announcement contains only sale and deferred token terms",()=>{
  assert.deepEqual(pumpDefaults(params),{soft:SOL,hard:params.maxGross});
  const pl=plan();
  assert.equal(pl.ok,true);
  assert.equal(pl.high.tokens,params.realTokens);
  assert.equal(pl.high.fee,pl.hard/20n);
  assert.equal(pl.walletCap,20000000n);
  assert.deepEqual(pl.terms,{name:"Example",symbol:"EX",uri:"",soft:SOL,hard:params.maxGross,
    start:0,end:86400,walletCap:0n,walletBps:200,fill:0});
  const fixed=plan({fill:1,immediate:false,start:stamp(120),end:stamp(86520),capMode:"fixed",walletCap:"1.1"});
  assert.deepEqual(fixed.terms,{...pl.terms,start:now+120,end:now+86520,walletCap:1100000000n,walletBps:0,fill:1});
  assert.equal(fixed.ok,true);
  assert.equal(plan({capMode:"off",walletCap:"1.1"}).terms.walletCap,0n);
});

test("missing quote or release, invalid caps, schedule, wallet, metadata and pooled terms block the review",()=>{
  assert.equal(plan({},{release:null}).ok,false);
  assert.equal(plan({},{wallet:null}).ok,false);
  for (const change of [
    {pumpParams:null},{fill:2},{quote:1},{customQuote:true},{handover:true},{mint:"existing"},
    {soft:"0.009"},{hard:"91.492610145"},{soft:"2",hard:"1"},{soft:"1,5"},{soft:"0"},{hard:""},
    {capMode:"fixed",walletCap:"100"},{capMode:"fixed",walletCap:"0.001"},{walletCapPct:"100.01"},
    {immediate:false,start:stamp(119),end:stamp(90000)},{immediate:false,start:stamp(180),end:stamp(86579)},
    {instantHours:"23"},{instantHours:"721"},{newProject:emptyProject()},
    {tm:{...draft.tm,name:"♥"}},{tm:{...draft.tm,symbol:"T S"}},{tm:{...draft.tm,mode:"old"}},
    {newProject:emptyProject(),tm:{...draft.tm,uri:"https://metadata.example.com/"+"a".repeat(180)}},
  ]) assert.equal(plan(change).ok,false,Object.keys(change).join(","));
});

test("each demand level requotes the entire buy before splitting each receipt",()=>{
  const sale={state:1,venue:PUMP,pump:params,quote:0,terms:{fill:0},soft:5n*SOL,hard:10n*SOL,
    raised:2n*SOL,walletCap:0n,tPresale:pumpQuote(params,10n*SOL).tokens};
  const {rows,atDemand}=personalOutcomes(sale,[],SOL);
  const total=7n*SOL+37n;
  const simulated=atDemand(total);
  const buy=pumpQuote(params,total);
  assert.equal(simulated.tokens,buy.tokens*SOL/total);
  assert.equal(simulated.back,(total-buy.accepted)*SOL/total);
  assert.equal(simulated.back+simulated.used,SOL);
  assert.equal(rows[0].tokens,pumpQuote(params,5n*SOL).tokens/5n);
  assert.equal(rows[1].tokens,0n);
  assert.equal(rows[1].back,SOL);
  assert.equal(rows[2].tokens,sale.tPresale/10n);
  assert.equal(rows[3].tokens,sale.tPresale*2n/25n);
  assert.equal(rows[3].back,SOL/5n);
});

test("curve purchase rounding can return a lamport even below the cap",()=>{
  const gross=1000000033n;
  const sale={state:1,venue:PUMP,pump:params,quote:0,terms:{fill:1},soft:SOL,hard:10n*SOL,
    raised:0n,walletCap:0n,tPresale:pumpQuote(params,10n*SOL).tokens};
  const {rows}=personalOutcomes(sale,[],gross);
  assert.equal(rows[1].tokens,pumpQuote(params,gross).tokens);
  assert.equal(rows[1].back,1n);
});
