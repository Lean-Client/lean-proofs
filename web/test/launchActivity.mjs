import assert from 'node:assert/strict';
import {test} from 'node:test';
import {deposits,fundingLinks,investigate,issuance} from '../src/launchActivity.js';
import {SYSTEM,TOKEN,TOKEN_2022,b58encode} from '../src/market.js';
import handler from '../api/launch-activity.js';
import {activityService} from '../src/activityService.js';

const addr=i=>b58encode(Buffer.alloc(32,i));
const [sale,mint,creator,vault,program,a,b,c,source,receipt,quoteVault,quote,ata]=Array.from({length:13},(_,i)=>addr(i+2));
const start=1797300000;
const nano=1000000000n;
const saleState=(overrides={})=>({prog:{program},slot:990,r:{now:start+5000,usdc:quote,l:{
  key:sale,vault,launcher:creator,mint,start,end:start+86400,quote:0,hard:2n*nano,terms:{fill:1},
  raised:2n*nano, ...overrides}}});
const data=(tag,...nums)=>{
 const v=Buffer.alloc(1+nums.length*8);v[0]=tag;
 nums.forEach((n,i)=>v.writeBigUInt64LE(n,1+8*i));
 return b58encode(v);
};
const sys=n=>{const d=Buffer.alloc(12);d[0]=2;d.writeBigUInt64LE(n,4);return b58encode(d);};
const tx=(idx,time,signer,calls,inners=[])=>{
 const keys=[signer],k=id=>{if(!keys.includes(id))keys.push(id);return keys.indexOf(id);};
 const ix=([p,ks,bytes,h=1])=>({programIdIndex:k(p),accounts:ks.map(k),data:bytes,stackHeight:h});
 return {slot:100+idx,blockTime:time,transactionIndex:idx,version:1,
   transaction:{signatures:[b58encode(Buffer.alloc(64,idx))],message:{accountKeys:keys,header:{numRequiredSignatures:1},instructions:calls.map(ix)}},
   meta:{err:null,innerInstructions:inners.length?[{index:0,instructions:inners.map(ix)}]:[]}};
};
const announced=tx(1,start-86400,creator,[[program,[sale,creator,ata,vault,mint],data(0)]]);
const credit=(id,time,wallet,amount,request=amount)=>tx(id,time,wallet,[[program,[sale,receipt,wallet,SYSTEM],data(2,request)]],
 [[SYSTEM,[wallet,sale],sys(amount),2]]);
const first=credit(8,start,a,nano);
const second=credit(9,start+192,b,nano,3n*nano);
const answer=rows=>async()=>({data:rows});
test("mint, checked burn, escrow and atomic announcements use transaction boundaries",async()=>{
 for(const tokenProgram of [TOKEN,TOKEN_2022]){
  const s=saleState({tPresale:700n,tPool:300n,tProtocol:0n,tTeam:0n});
  s.r.mint={tokenProgram,decimals:6};
  const checkAmount=(tag,amount)=>{const d=Buffer.alloc(10);d[0]=tag;d[9]=6;d.writeBigUInt64LE(amount,1);return b58encode(d)};
  const initialize=[tokenProgram,[mint],b58encode(Buffer.from([20,6,...Buffer.alloc(33)]))];
  const issue=[tokenProgram,[mint,ata,creator],checkAmount(14,1200n)];
  const burn=[tokenProgram,[ata,mint,creator],checkAmount(15,200n)];
  const announce=[program,[sale,creator,ata,vault,mint],data(0)];
  const extra=[tokenProgram,[mint,ata,creator],data(7,100n)];
  const escrow=(x,amount="1000")=>{
   x.meta.postTokenBalances=[{mint,programId:tokenProgram,accountIndex:x.transaction.message.accountKeys.indexOf(vault),uiTokenAmount:{decimals:6,amount}}];
   return x;
  };
  const early=tx(1,start-300,creator,[initialize,issue,burn]);
  const end=escrow(tx(2,start-240,creator,[announce]));
  const review=(rows,anchor)=>issuance(s,answer(rows),anchor);
  const q=await review([early,end]);
  assert.equal(q.status,"matched");assert.equal(q.before_announcement_tx,"1000");
  assert.equal(q.minted,"1200");assert.equal(q.burned,"200");assert.equal(q.escrow_after_announcement_tx,"1000");
  const atomic=await review([escrow(tx(2,start-240,creator,[initialize,issue,burn,announce]))]);
  assert.equal(atomic.status,"matched");assert.equal(atomic.before_announcement_tx,"0");
  assert.equal((await review([escrow(tx(2,start-240,creator,[initialize,issue,burn,announce,extra]))])).status,"mismatch");
  assert.equal((await review([early,escrow(structuredClone(end),"999")])).status,"mismatch");
  assert.equal((await review([early,end],{...q.announcement,slot:1})).status,"unknown");
  for(const rows of [[early],[end],[early,early,end],[end,early],[escrow(tx(1,start,creator,[announce,initialize,issue,burn]))]]){
   assert.equal((await review(rows)).status,"unknown");
  }
  s.r.l.pump=true;
  assert.equal((await issuance(s,async()=>assert.fail())).status,"curve");
 }
});
const run=(rows,s=saleState())=>deposits(s,answer(rows));
test("reconcile actual capped credits, not gross request, with a duplicate, donation and clipped fill",async()=>{
 const donation=tx(5,start-10,creator,[[SYSTEM,[creator,sale],sys(4n*nano)]]);
 const {history:h}=await run([announced,donation,first,first,second]);
 assert.equal(h.status,"reconciled");assert.equal(h.wallets,2);assert.equal(h.fill_seconds,192);
 assert.equal(h.first_1m_bps,5000);assert.equal(h.first_5m_bps,10000);assert.equal(h.top_1_bps,5000);
 assert.equal(h.top_5_bps,10000);assert.equal(h.creator_bps,0);assert.equal(h.observed_base_units,"2000000000");
 assert.equal(h.cap_milestones[50].seconds,0);
});
test("pro rata crossing is not a fill, skipped and malformed credits never become percentages",async()=>{
 const tail=credit(9,start+192,creator,nano);
 const {history:h}=await run([announced,first,tail],saleState({terms:{fill:0},hard:nano}));
 assert.equal(h.fill_seconds,null);assert.equal(h.cap_milestones[100].seconds,0);assert.equal(h.creator_bps,5000);
 const wrong=structuredClone(second);wrong.transaction.message.accountKeys[0]=source;
 wrong.meta.innerInstructions[0].instructions[0].accounts[1]=0;
 for(const rows of [[announced,first],[first,announced,second],[announced,first,wrong],[announced,second,first],
   [announced,first,{...second,meta:{err:{}}}],[announced,first,{...second,slot:991}]]){
   const {history:h}=await run(rows);
   assert.notEqual(h.status,"reconciled");assert.equal(h.top_1_bps,null);assert.equal(h.fill_seconds,null);
 }
 const timed=(await run([announced,first,{...second,blockTime:null}])).history;
 assert.equal(timed.status,"reconciled");assert.equal(timed.first_5m_bps,null);
 assert.equal(timed.fill_seconds,null);assert.equal(timed.first_credit.at,null);
});
test("SPL Token fee extension uses actual quote vault delta and binds the mint and program",async()=>{
 const s=saleState({quote:1,extendedQuote:true,quoteVault,quoteDecimals:6,raised:950n});
 const create=tx(1,start-100,creator,[[program,[sale,creator,ata,vault,mint,a,b,c,quoteVault,quote],data(1)]]);
 const bytes=Buffer.alloc(10);bytes[0]=12;bytes.writeBigUInt64LE(1000n,1);bytes[9]=6;
 const deposit=tx(2,start,a,[[program,[sale,receipt,a,ata,quoteVault,quote,TOKEN],data(3,1000n,900n)]],
   [[TOKEN,[ata,quote,quoteVault,a],b58encode(bytes),2]]);
 const row=amount=>[{accountIndex:deposit.transaction.message.accountKeys.indexOf(quoteVault),mint:quote,uiTokenAmount:{amount}}];
 deposit.meta.preTokenBalances=row("88");deposit.meta.postTokenBalances=row("1038");
 assert.equal((await run([create,deposit],s)).history.status,"reconciled");
 deposit.meta.postTokenBalances=row("1200");
 assert.equal((await run([create,deposit],s)).history.top_1_bps,null);
 deposit.meta.postTokenBalances=row("1038");
 s.r.usdc=a;assert.notEqual((await run([create,deposit],s)).history.status,"reconciled");
});
test("direct funding includes evidence, repeats deduplicate, same slot ordering excludes later payments",async()=>{
 const s=saleState(), ledger=await run([announced,first,second]);
 const batch=tx(4,start-5,source,[[SYSTEM,[source,a],sys(nano)],[SYSTEM,[source,b],sys(nano)]]);
 const dust=tx(5,start-4,creator,[[SYSTEM,[creator,a],sys(9999999n)]]);
 const later=tx(10,start+10,creator,[[SYSTEM,[creator,a],sys(nano)]]);
 later.slot=first.slot;later.blockTime=start;
 const old=tx(2,start-86401,creator,[[SYSTEM,[creator,b],sys(nano)]]);
 const direct=tx(3,start-100,creator,[[SYSTEM,[creator,b],sys(nano)]]);
 const links=await fundingLinks(s,ledger,async(_,[key,opts])=>{
  assert.equal(opts.commitment,"finalized");
  return {data:key===a?[later,first,dust,batch]:key===b?[second,batch]:key===creator?[later,dust,direct,old]:[batch,batch]};
 });
 assert.equal(links.wallets_checked,2);assert.equal(links.sources_checked,2);
 assert.equal(links.groups.length,2);
 assert.deepEqual(links.groups[0].wallets,[b]);assert.equal(links.groups[0].combined_bps,5000);
 assert.equal(links.groups[1].recipients,2);assert.equal(links.groups[1].batch_transfers,true);
 assert.equal(links.groups[1].combined_bps,10000);assert.equal(links.groups[1].transfers[0].deposit_lamports,String(nano));
 const missed=await fundingLinks(s,ledger,async()=>{throw Error()});
 assert.equal(missed.wallets_checked,0);assert.equal(missed.complete,false);
});
test("pending and incomplete sale data never initiate arbitrary history queries",async()=>{
 const s=saleState({raised:0n});s.r.now=start-1;
 const none=async()=>assert.fail("unexpected query");
 assert.equal((await deposits(s,none)).history.status,"pending");
 const {history}=await run([announced]);assert.equal(history.status,"partial");
 await assert.rejects(investigate({...s,b:{frozen:false}},none,none));
 const result={setHeader(){},status(n){this.code=n;return this},end(){},json(){}};
 await handler({method:"POST"},result);assert.equal(result.code,405);
 await handler({method:"GET",query:{presale:sale,rpc:"custom"}},result);assert.equal(result.code,400);
 await handler({method:"GET",query:{presale:[sale]}},result);assert.equal(result.code,400);
 const read=activityService({pins:{},endpoint:null,request:none});
 await assert.rejects(read(sale),/unavailable/);
});
