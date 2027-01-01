// Only known Fair Launch programs from the finalized review may select a history.
// Address history is an indexed read. Check each credit against the successful
// program instruction and its transfer, then reconcile gross credits to the sale.
import {Buffer} from "node:buffer";
import {SYSTEM,TOKEN,TOKEN_2022,isKey,b58decode} from "./market.js";
import {ANNOUNCED,FINALIZED,RECLAIMED,refundable,shares,usedOf,vested,walletCapAt} from "./launch.js";

const check=ok=>{if(!ok)throw Error("Incomplete launch activity");};
const int=n=>Number.isSafeInteger(n)&&n>=0;
export const address=s=>typeof s==="string" && /^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(s) && isKey(s);
const signature=s=>typeof s==="string" && /^[1-9A-HJ-NP-Za-km-z]{64,88}$/.test(s) && b58decode(s).length===64;
const timestamp=n=>int(n)&&n>0&&n<1e11?new Date(n*1000).toISOString():null;
const bps=(n,d)=>d>0n&&n>=0n&&n<=d?Number(n*10000n/d):null;
const sum=xs=>xs.reduce((a,b)=>a+b,0n);
const before=(a,b)=>a.slot-b.slot||a.index-b.index||a.order-b.order;
const base=Object.freeze({encoding:"json",transactionDetails:"full",maxSupportedTransactionVersion:1,commitment:"finalized"});
const PAGE=80, PAGES=12, WALLETS=12, WALLET_TX=25, MIN_SOL=10000000n;
const readData=(raw,max)=>{check(typeof raw==="string"&&raw.length<=max);return Buffer.from(b58decode(raw));};
const reference=e=>({signature:e.sig,slot:e.slot,transaction_index:e.index,instruction:e.path,at:timestamp(e.time)});

function unpack(x) {
  const m=x.transaction.message, sig=x.transaction.signatures[0], idx=x.transactionIndex;
  check(x.meta?.err===null && int(x.slot) && int(idx) && signature(sig));
  const n=m.header.numRequiredSignatures;
  check(int(n)&&n>0&&n<=m.accountKeys.length&&Array.isArray(m.instructions));
  const keys=[...m.accountKeys,...x.meta.loadedAddresses?.writable||[],...x.meta.loadedAddresses?.readonly||[]];
  const key=i=>{check(int(i)&&i<keys.length);return keys[i];};
  const calls=[];
  function append(ix,path,height){
    check(Array.isArray(ix.accounts));
    calls.push({program:key(ix.programIdIndex),keys:ix.accounts.map(key),ids:ix.accounts,data:ix.data,
      height,order:calls.length,path});
  }
  const nests=new Map();
  for(const g of x.meta.innerInstructions||[]){
    check(int(g.index)&&g.index<m.instructions.length&&!nests.has(g.index));
    nests.set(g.index,g.instructions);
  }
  m.instructions.forEach((ix,i)=>{
    append(ix,String(i),1);
    (nests.get(i)||[]).forEach((inner,j)=>append(inner,i+"."+j,inner.stackHeight));
  });
  return {sig,slot:x.slot,index:idx,time:timestamp(x.blockTime)?x.blockTime:null,calls,keys,
    signers:new Set(m.accountKeys.slice(0,n)),meta:x.meta};
}
function native(ix){
  if(ix.program!==SYSTEM||ix.keys.length!==2||ix.data?.length>18)return;
  const d=readData(ix.data,18);
  if(d.length===12&&d.readUInt32LE(0)===2)return d.readBigUInt64LE(4);
}
function credit(tx,call,l,d,quoteMint) {
  const wallet=call.keys[2], ceiling=d.readBigUInt64LE(1);
  check(address(wallet)&&ceiling>0n&&int(call.height));
  // A transfer outside the invocation (including a direct donation) cannot count.
  const children=[];
  for(let i=call.order+1;i<tx.calls.length;i++){
    const child=tx.calls[i];
    check(int(child.height));
    if(child.height<=call.height)break;
    if(child.height===call.height+1)children.push(child);
  }
  let amount;
  if(!l.quote){
    const found=children.filter(c=>c.keys[0]===wallet&&c.keys[1]===l.key&&native(c)!=null);
    check(found.length===1);
    amount=native(found[0]);
  }else{
    check(call.keys[4]===l.quoteVault&&call.keys[5]===quoteMint&&call.keys[6]===(l.quoteTokenProgram||TOKEN));
    const transfers=children.filter(c=>[TOKEN,TOKEN_2022].includes(c.program)&&c.program===call.keys[6]&&
      c.keys[0]===call.keys[3]&&c.keys[1]===call.keys[5]&&c.keys[2]===l.quoteVault&&c.keys[3]===wallet);
    check(transfers.length===1);
    const td=readData(transfers[0].data,32);
    check(td[0]===12&&td.length===10&&td[9]===l.quoteDecimals);
    amount=td.readBigUInt64LE(1);
    if(l.extendedQuote){
      // Net credits only. Do not guess how to divide a shared vault delta.
      check(tx.calls.filter(c=>c.keys.includes(l.quoteVault)&&!c.path.includes(".")).length===1 &&
        tx.calls.filter(c=>c.program===call.program&&c.keys[0]===l.key).length===1&&call.height===1);
      const balance=rows=>{
        const b=rows.filter(row=>row.accountIndex===call.ids[4]&&row.mint===call.keys[5]);
        check(b.length===1&&/^[0-9]{1,20}$/.test(b[0].uiTokenAmount.amount));
        return BigInt(b[0].uiTokenAmount.amount);
      };
      const net=balance(tx.meta.postTokenBalances)-balance(tx.meta.preTokenBalances);
      check(net<=amount&&net>=d.readBigUInt64LE(9));
      amount=net;
    }
  }
  check(amount>0n&&amount<=ceiling&&(l.terms.fill===1||l.extendedQuote||amount===ceiling));
  return {wallet,receipt:call.keys[1],amount,time:tx.time,sig:tx.sig,slot:tx.slot,index:tx.index,order:call.order,path:call.path};
}

// Track receipts separately from wallets. On releases that allow multiple
// receipts, rounding is per receipt. A claim can return excess quote and
// distribute tokens in one instruction. It is not a separate failed-sale refund.
function replayLedger(s){
  const {l,auth,mint,now,usdc}=s.r, q=l.quoteMint||usdc, qt=l.quoteTokenProgram||TOKEN;
  const receipts=new Map(), byWallet=new Map();
  let loaded=0n, paid=0n, claimed=0n, maximum=null, valid=true, capValid=true;
  let settlement=null, reclaim=null, firstClaim=null, firstRefund=null, claims=0, refunds=0;
  let timeValid=true, previous=0;
  const settled=l.state===FINALIZED, reclaimed=l.state===RECLAIMED;
  const fails=reclaimed||l.state===ANNOUNCED&&refundable(l,now);
  // Validate accepted quote from the terms, including Pump's exact-out cost.
  let accepted=null;
  if(settled)try{
    check(l.raised>=l.soft&&l.used>0n&&l.used<=l.raised&&l.used===usedOf({...l,state:ANNOUNCED})&&
      l.opened>=l.start&&l.opened<=now&&l.opened<l.deadline&&
      (l.opened>=l.end||!l.scheduled&&l.terms.fill===1&&l.raised===l.hard));
    accepted=l.used;
  }catch{valid=false;}
  const recordTime=time=>{
    if(!timestamp(time)||time<previous||time>now)timeValid=false;
    previous=time;
  };
  function deposit(e){
    recordTime(e.time);
    const row=receipts.get(e.receipt), next=(byWallet.get(e.wallet)||0n)+e.amount;
    if(settlement||reclaim||refunds||!address(e.receipt)||row&&row.wallet!==e.wallet)valid=false;
    receipts.set(e.receipt,{wallet:e.wallet,amount:(row?.amount||0n)+e.amount});
    // The variable limit uses gross credits immediately BEFORE each payment.
    // A cap computed from the current total can overstate historical capacity.
    try{
      const cap=walletCapAt(l,loaded);
      if(cap<=0n||next>cap)capValid=false;
      else if(maximum===null||cap>maximum)maximum=cap;
    }catch{capValid=false;}
    loaded+=e.amount;
    byWallet.set(e.wallet,next);
  }
  function observe(tx,c,d,anchored){
    const op=d[0], k=c.keys;
    if(op===10||op===11)return; // Team vesting and LP handling are out of scope.
    const ref=reference({...tx,path:c.path});
    recordTime(tx.time);
    try{
      check(anchored&&address(auth)&&k[0]===l.key);
      if(op===4){
        check(accepted!==null&&!settlement&&loaded===l.raised&&k[2]===auth&&address(l.pool));
        if(l.pump)check(d.length===1&&k[3]===l.mint&&k[4]===l.vault&&k[5]===l.pool);
        else{
          // Pool index in the venue-specific suffix after the 13 shared keys.
          const poolIndex={1:13,2:15,3:16,4:13,5:13}[l.venue];
          const widths={1:[2],2:[2],3:[34],4:l.extendedQuote?[8]:[2,3],5:[5]};
          check(widths[l.venue]?.includes(d.length)&&k[3]===l.vault&&k[4]===l.mint&&
            k[5]===mint.tokenProgram&&k[poolIndex]===l.pool&&(!l.quote||k[6]===l.quoteVault&&k[7]===q));
        }
        settlement=ref;
      }else if(op===9){
        check(reclaimed&&!reclaim&&d.length===1&&k[1]===l.launcher&&k[3]===l.vault&&
          k[4]===l.mint&&k[5]===auth&&k[6]===mint.tokenProgram);
        reclaim=ref;
      }else{
        const row=receipts.get(k[1]);
        check(loaded===l.raised&&row&&row.wallet===k[2]);
        if(op===(l.quote?6:5)){
          check(settlement&&d.length===(l.extendedQuote?2:1)&&k[4]===l.vault&&k[5]===l.mint&&
            k[6]===auth&&k[7]===mint.tokenProgram&&(!l.quote||k[9]===l.quoteVault&&k[10]===q&&k[11]===qt));
          const split=shares(l,row.amount,accepted);
          claimed+=split.tokens;paid+=split.back;
          firstClaim??=ref;claims++;
        }else{
          check(fails&&op===(l.quote?8:7)&&d.length===1&&
            (!l.quote||k[4]===l.quoteVault&&k[5]===q&&k[6]===auth&&k[7]===qt));
          paid+=row.amount;
          firstRefund??=ref;refunds++;
        }
        receipts.delete(k[1]);
      }
    }catch{valid=false;}
  }
  function matches(){
    return valid&&loaded===l.raised&&BigInt(receipts.size)===l.open&&claimed===l.claimed&&
      paid===l.paidBack&&!!settlement===settled&&!!reclaim===reclaimed;
  }
  function summary(h,exhausted){
    const matched=h.status==="reconciled"&&matches();
    const status=h.status==="pending"||h.status==="unknown"?h.status:matched?"reconciled":"partial";
    const ref=x=>x&&{...x,at:timeValid?x.at:null};
    return {status,outcome:settled?accepted!==null?"settled":"unknown":reclaimed?"reclaimed":fails?"refundable":l.state===ANNOUNCED?"pending":"unknown",
      currency:l.customQuote?"SPL":l.quote?"USDC":"SOL",quote_mint:l.quote?q:null,quote_decimals:l.quoteDecimals??(l.quote?null:9),
      announced_at:timestamp(l.announced),opens_at:timestamp(l.start),scheduled_end_at:timestamp(l.end),
      settled_at:accepted!==null?timestamp(l.opened):null,
      announcement:ref(h.announcement),first_credit:ref(h.first_credit),last_credit:ref(h.last_credit),
      settlement:ref(settlement),reclaim:ref(reclaim),first_claim:ref(firstClaim),first_refund:ref(firstRefund),
      claims_observed:claims,refunds_observed:refunds,receipts_open:l.open?.toString()??null,
      gross_base_units:String(l.raised),accepted_base_units:accepted?.toString()??null,
      excess_base_units:accepted!==null?String(l.raised-accepted):null,
      recorded_quote_back_base_units:l.paidBack?.toString()??null,recorded_tokens_claimed_base_units:l.claimed?.toString()??null,
      counters_match:matched,index_exhausted:exhausted,
      limits:"Finalized sale counters and successful indexed instructions through the snapshot. Stops at matching counters or the history limit. Counts are receipts observed, possibly incomplete. Gross is credited quote before refunds. Accepted is settled quote before fees. Excess precedes receipt rounding and returns with claims. Refunds are separate failed-sale receipts. Recorded returns and claims are gross program counters, not verified recipient balances. Block times are approximate."};
  }
  return {deposit,observe,matches,summary,recordTime,cap:()=>capValid?maximum:null};
}

export async function deposits(s,rpc){
  const {l,now}=s.r, prog=s.prog.program, seen=new Set(), events=[];
  const replay=replayLedger(s);
  let pages=0, scanned=0, valid=true, announced=null, total=0n, last=null, cursor, exhausted=false;
  const pending=now<l.start&&l.raised===0n&&l.state!==RECLAIMED;
  if(!pending||timestamp(l.announced))try{
    for(;pages<PAGES;){
      let reply;
      try{
        reply=await rpc("getTransactionsForAddress",[l.key,{...base,sortOrder:"asc",limit:PAGE,
          filters:{status:"succeeded",slot:{lte:s.slot}},...(cursor?{paginationToken:cursor}:{})}]);
      }catch{
        // A missing tail of payout history does not erase reconciled gross credits.
        if(announced&&total===l.raised)break;
        throw Error("Missing credit history");
      }
      check(Array.isArray(reply?.data)&&reply.data.length<=PAGE);
      pages++;
      for(const raw of reply.data){
        const tx=unpack(raw);
        if(seen.has(tx.sig))continue;
        check(tx.slot<=s.slot&&(!last||tx.slot>last.slot||tx.slot===last.slot&&tx.index>last.index));
        seen.add(tx.sig); last=tx; scanned++;
        for(const c of tx.calls){
          if(c.program!==prog||c.keys[0]!==l.key)continue;
          const d=readData(c.data,2500);
          if(d[0]===0||d[0]===1){
            check(!announced&&!events.length&&d[0]===(l.quote?1:0)&&c.keys[1]===l.launcher&&
              c.keys[l.pump?3:4]===l.mint&&c.keys[l.pump?4:3]===l.vault);
            if(l.quote)check(c.keys[8]===l.quoteVault&&c.keys[9]===(l.quoteMint||s.r.usdc));
            replay.recordTime(tx.time);
            announced=reference({...tx,path:c.path});continue;
          }
          if(d[0]!==2&&d[0]!==3){replay.observe(tx,c,d,!!announced);continue;}
          check(announced && d[0]===(l.quote?3:2)&&d.length===(l.extendedQuote?17:9));
          const e=credit(tx,c,l,d,l.quoteMint||s.r.usdc);
          events.push(e);total+=e.amount;replay.deposit(e);
        }
      }
      exhausted=!reply.paginationToken;
      if(exhausted||!reply.data.length||announced&&(pending||replay.matches()))break;
      check(typeof reply.paginationToken==="string"&&reply.paginationToken!==cursor&&reply.paginationToken.length<=256);
      cursor=reply.paginationToken;
    }
  }catch{valid=false;}
  const ok=!pending&&valid&&!!announced&&total===l.raised;
  const status=pending?"pending":ok?"reconciled":scanned?"partial":"unknown";
  const balances=new Map(), first=new Map();
  for(const e of events){
    if(!first.has(e.wallet))first.set(e.wallet,e);
    balances.set(e.wallet,(balances.get(e.wallet)||0n)+e.amount);
  }
  const rank=[...balances].sort((a,b)=>a[1]===b[1]?before(first.get(a[0]),first.get(b[0])):a[1]>b[1]?-1:1);
  const share=n=>ok?bps(n,l.raised):null;
  const top=n=>share(sum(rank.slice(0,n).map(([,v])=>v)));
  const timed=ok&&events.length>0&&events.every((e,i)=>(!i||e.time>=events[i-1].time)&&e.time!=null&&e.time>=l.start&&e.time<l.end&&e.time<=now);
  const evidence=e=>({...reference(e),at:timed?timestamp(e.time):null});
  const early=n=>timed?share(sum(events.filter(e=>e.time<l.start+n).map(e=>e.amount))):null;
  let running=0n;
  const milestones={};
  if(ok)for(const e of events){
    running+=e.amount;
    for(const p of [10,50,100])if(!milestones[p]&&running*100n>=l.hard*BigInt(p))
      milestones[p]={...evidence(e),seconds:timed?e.time-l.start:null};
  }
  const history={status,wallets:balances.size,credits:events.length,transactions_checked:scanned,
    observed_base_units:String(total),recorded_base_units:String(l.raised),announcement:announced,
    basis:"Gross credited deposits before refunds, relative to recorded deposits at the snapshot. Times use approximate indexed block timestamps.",
    first_deposit_at:timed?timestamp(events[0].time):null,first_credit:ok&&events.length?evidence(events[0]):null,
    last_credit:ok&&events.length?evidence(events.at(-1)):null,
    cap_milestones:milestones,fill_seconds:l.terms.fill===1?milestones[100]?.seconds??null:null,
    capacity_rule:l.terms.fill===1?"stop_at_hard_cap":"continue_and_refund_excess",
    first_1m_bps:early(60),first_5m_bps:early(300),first_1h_bps:early(3600),
    top_1_bps:top(1),top_5_bps:top(5),top_10_bps:top(10),creator_bps:share(balances.get(l.launcher)||0n),
    largest:ok?rank.slice(0,10).map(([wallet,n])=>({wallet,amount_base_units:String(n),bps:share(n),first:evidence(first.get(wallet))})):[],
    limit_transactions:PAGE*PAGES};
  history.replay=replay.summary(history,exhausted);
  return {history,rank,balances,first,share,maximumCap:ok?replay.cap():null};
}

// Prefer high balances AND the first wallets. A public wallet can be an exchange,
// relayer or payroll service. Never join a connected component into a single owner.
function transferEdge(tx,ix,wallet,event,excluded) {
  const source=ix.keys[0];
  if(!event||event.time===null||tx.time===null||tx.time>event.time||tx.time<event.time-86400||
     ix.height!==1||ix.keys[1]!==wallet||source===wallet||excluded.has(source)||
     !tx.signers.has(source)||before({...tx,order:ix.order},event)>=0)return;
  const amount=native(ix);
  if(amount==null||amount<MIN_SOL||!address(source))return;
  return {from:source,to:wallet,lamports:String(amount),...reference({...tx,path:ix.path})};
}

// Search another direction too. Only check the creator and the strongest shared
// senders from the sample, and only count recipients who contributed afterwards.
async function outgoing(source,first,rpc,excluded){
  const dates=[...first.values()].map(x=>x.time).filter(t=>t!=null);
  check(dates.length>0);
  const reply=await rpc("getTransactionsForAddress",[source,{...base,limit:PAGE,sortOrder:"desc",
    filters:{status:"succeeded",blockTime:{gte:Math.min(...dates)-86400,lte:Math.max(...dates)}}}]);
  check(Array.isArray(reply?.data)&&reply.data.length<=PAGE);
  const edges=[];
  for(const raw of reply.data){
    const tx=unpack(raw);
    for(const ix of tx.calls){
      if(ix.keys[0]!==source||!first.has(ix.keys[1]))continue;
      const edge=transferEdge(tx,ix,ix.keys[1],first.get(ix.keys[1]),excluded);
      if(edge)edges.push(edge);
    }
  }
  return edges;
}
async function incoming(wallet,event,rpc,excluded){
  const txs=await rpc("getTransactionsForAddress",[wallet,{...base,limit:WALLET_TX,sortOrder:"desc",
    filters:{status:"succeeded",slot:{lte:event.slot}}}]);
  check(Array.isArray(txs?.data)&&txs.data.length<=WALLET_TX);
  const seen=new Set(), edges=[];
  let anchor=false, reachedStart=false,missing=false,last=null;
  for(const raw of txs.data){
    const tx=unpack(raw);
    if(seen.has(tx.sig))continue;
    seen.add(tx.sig);
    check(tx.slot<=event.slot&&(!last||last.slot>tx.slot||last.slot===tx.slot&&last.index>tx.index));
    if(tx.time===null||last&&tx.time>last.time)missing=true;
    last=tx;
    if(tx.sig===event.sig&&tx.index===event.index&&tx.slot===event.slot)anchor=true;
    if(tx.slot>event.slot||event.time===null||tx.time===null||tx.time>event.time)continue;
    if(tx.time<event.time-86400){reachedStart=true;continue;}
    for(const ix of tx.calls){
      const edge=transferEdge(tx,ix,wallet,event,excluded);
      if(edge)edges.push(edge);
    }
  }
  check(anchor&&event.time!==null);
  return {edges,limited:missing||!reachedStart&&(!!txs.paginationToken||txs.data.length===WALLET_TX)};
}
export async function fundingLinks(s,ledger,rpc) {
  const {l}=s.r,{rank,first,balances,share,history}=ledger;
  const sample=[...new Set([...rank.slice(0,6).map(x=>x[0]),...[...first.keys()].slice(0,6),...rank.map(x=>x[0])])].slice(0,WALLETS);
  const bySource=new Map();
  const excluded=new Set([l.key,l.vault,l.quoteVault,l.pool,l.mint,SYSTEM,TOKEN,TOKEN_2022,s.prog.program]);
  let checked=0,limited=0;
  const queue=sample.slice();
  const remember=edge=>{
    if(!bySource.has(edge.from))bySource.set(edge.from,new Map());
    const byWallet=bySource.get(edge.from),wallet=edge.to;
    if(!byWallet.has(wallet)||BigInt(byWallet.get(wallet).lamports)<BigInt(edge.lamports))byWallet.set(wallet,edge);
  };
  async function worker(){
    while(queue.length){
      const wallet=queue.shift();
      try{
        const result=await incoming(wallet,first.get(wallet),rpc,excluded);
        checked++;
        if(result.limited)limited++;
        result.edges.forEach(remember);
      }catch{/* Keep failed lookups out of coverage. */}
    }
  }
  if(history.status==="reconciled")await Promise.all([worker(),worker(),worker()]);
  let sources=0;
  if(history.status==="reconciled"&&first.size){
    const related=[...bySource].filter(([key,rows])=>key!==l.launcher&&rows.size>=2)
      .sort(([a,x],[b,y])=>y.size-x.size||a.localeCompare(b)).slice(0,2);
    await Promise.all([l.launcher,...related.map(([key])=>key)].map(async key=>{
      try{(await outgoing(key,first,rpc,excluded)).forEach(remember);sources++;}catch{/* Never count a failed read. */}
    }));
  }
  const groups=[], memberships=new Map();
  for(const [source,byWallet] of bySource){
    const kind=source===l.launcher?"creator":balances.has(source)?"participant":"shared";
    if(kind==="shared"&&byWallet.size<2)continue;
    const wallets=[...byWallet.keys()].sort();
    for(const wallet of wallets)memberships.set(wallet,(memberships.get(wallet)||0)+1);
    const transfers=wallets.map(k=>({...byWallet.get(k),deposit_lamports:l.quote?null:String(balances.get(k)),
      first_deposit_at:history.first_deposit_at?timestamp(first.get(k).time):null,
      first_deposit_signature:first.get(k).sig,first_deposit_base_units:String(first.get(k).amount)}));
    groups.push({source,kind,wallets,recipients:wallets.length,batch_transfers:new Set(transfers.map(x=>x.signature)).size<transfers.length,combined_bps:share(sum(wallets.map(k=>balances.get(k)))),
      transfers:transfers.slice(0,12)});
  }
  const priority={creator:0,participant:1,shared:2};
  groups.sort((a,b)=>priority[a.kind]-priority[b.kind]||b.recipients-a.recipients||a.source.localeCompare(b.source));
  const shown=groups.slice(0,6).map(group=>{
    // Compute across all observed recipients before truncating addresses for display.
    const {wallets}=group, many=wallets.length>1;
    const firsts=wallets.map(k=>first.get(k)), times=firsts.map(e=>e.time);
    const amounts=firsts.map(e=>e.amount), max=amounts.reduce((a,b)=>a>b?a:b);
    const combined=sum(wallets.map(k=>balances.get(k))), cap=ledger.maximumCap??null;
    const evidence={
      first_deposit_span_seconds:many&&history.first_deposit_at?Math.max(...times)-Math.min(...times):null,
      similar_first_amounts:many?amounts.every(n=>n*100n>=max*99n):null,
      overlap_wallets:wallets.filter(k=>memberships.get(k)>1).length,
      combined_base_units:String(combined),single_wallet_cap_base_units:cap?.toString()??null,
      above_single_wallet_cap:cap===null?null:combined>cap,
      limits:"First credits are similar if each is within 1% of the largest. Overlap counts recipients in other observed groups, including omitted groups. The comparison uses the highest single-wallet limit immediately before any recorded credit. Popular round amounts and caps can produce similar deposits. This does not identify a common owner or a rule violation."};
    return {...group,wallets:wallets.slice(0,60),evidence};
  });
  return {sources_checked:sources,wallets_checked:checked,wallets_total:rank.length,complete:checked>0&&checked===rank.length&&!limited,
    wallets_limited:limited,group_count:groups.length,groups:shown,
    method:"Up to 12 contributors, first six by credited amount and first six by time, backfilled by amount. Last 25 transactions through the first deposit slot. Direct signed SOL transfers of at least 0.01 SOL in the preceding 24h. Also compare up to 80 transactions per source for the creator and two shared senders against all first deposits. Largest observed transfer per recipient, up to 12 examples and 60 recipient addresses per group. Shares include all observed recipients. At most six groups.",
    limits:"Recipient shares can overlap. Excludes the sender’s deposits. Exchanges and services can fund unrelated wallets. Transfers do not establish common ownership, coordination, or the source of any particular deposit. Indirect and token transfers are outside this check."};
}

// Compare the ordinary SPL issuance record with actual escrow custody. A
// separate mint transaction can be routine launch setup. Never infer who
// controlled the tokens between transactions, or what happened off chain.
export async function issuance(s,rpc,announcement) {
  const {l,mint}=s.r;
  if(l.pump)return {status:"curve",note:"The curve creates its mint at settlement. This pre-announcement check does not cover curve issuance."};
  const limits="First 80 successful indexed mint transactions through the announcement transaction. Standard SPL MintTo and Burn instructions, including checked variants and inner calls. No complete transfer history, confidential supply accounting or inference about insider access.";
  let checked=0;
  try{
    const token=mint.tokenProgram;
    check([TOKEN,TOKEN_2022].includes(token)&&int(mint.decimals)&&mint.decimals<=255);
    const reply=await rpc("getTransactionsForAddress",[l.mint,{...base,limit:PAGE,sortOrder:"asc",
      filters:{status:"succeeded",slot:{lte:announcement?.slot??s.slot}}}]);
    check(Array.isArray(reply?.data)&&reply.data.length<=PAGE);
    let init=null,created=0n,destroyed=0n,last=null,tx=null,anchor=null,prior=0n;
    const examples=[],seen=new Set();
    let count=0;
    for(const x of reply.data){
      tx=unpack(x);
      check(Array.isArray(x.meta.innerInstructions)&&tx.slot<=s.slot&&!seen.has(tx.sig)&&
        (!last||tx.slot>last.slot||tx.slot===last.slot&&tx.index>last.index));
      seen.add(tx.sig);last=tx;checked++;
      prior=created-destroyed;
      for(const ix of tx.calls){
        if(ix.program===s.prog.program&&ix.keys[0]===l.key){
          const tag=readData(ix.data,2500)[0];
          if(tag===0||tag===1){
            check(init&&!anchor&&tag===(l.quote?1:0)&&ix.keys[1]===l.launcher&&ix.keys[3]===l.vault&&ix.keys[4]===l.mint);
            anchor=reference({...tx,path:ix.path});
          }
        }
        if(ix.program!==token||!ix.keys.slice(0,2).includes(l.mint))continue;
        const d=readData(ix.data,6000),tag=d[0],at=reference({...tx,path:ix.path});
        if([0,20].includes(tag)&&ix.keys[0]===l.mint){
          check(!init&&d.length>=35&&d[1]===mint.decimals);
          init=at;continue;
        }
        const add=tag===7||tag===14;
        if((!add&&tag!==8&&tag!==15)||ix.keys[add?0:1]!==l.mint)continue;
        check(init&&ix.keys.length>=3&&(tag<14?d.length===9:d.length===10&&d[9]===mint.decimals));
        const amount=d.readBigUInt64LE(1),account=ix.keys[add?1:0];
        check(address(account));
        if(add)created+=amount;else destroyed+=amount;
        check(created>=destroyed);
        count++;
        if(examples.length<8)examples.push({...at,kind:add?"mint":"burn",token_account:account,base_units:String(amount)});
      }
      if(anchor)break;
    }
    check(init&&anchor&&(!announcement||["signature","slot","transaction_index","instruction"].every(k=>anchor[k]===announcement[k])));
    const vault=tx.meta.postTokenBalances.filter(b=>tx.keys[b.accountIndex]===l.vault);
    check(vault.length===1&&vault[0].mint===l.mint&&vault[0].programId===token&&
      vault[0].uiTokenAmount.decimals===mint.decimals&&/^[0-9]{1,20}$/.test(vault[0].uiTokenAmount.amount));
    const escrow=BigInt(vault[0].uiTokenAmount.amount),allocated=l.tPresale+l.tPool+l.tTeam+l.tProtocol;
    const net=created-destroyed;
    return {status:escrow===allocated&&net===allocated&&allocated>0n?"matched":"mismatch",
      limits,transactions_checked:checked,initialized:init,announcement:anchor,
      before_announcement_tx:String(prior),minted:String(created),burned:String(destroyed),
      net_issued:String(net),escrow_after_announcement_tx:String(escrow),allocated:String(allocated),
      decimals:mint.decimals,event_count:count,examples};
  }catch{return {status:"unknown",transactions_checked:checked,limits};}
}

function distribution(s) {
  const {l,mint,now}=s.r;
  if(l.pump)return {basis:"pump_curve",mint_pending:!!mint.pending,
    note:"Mint creation and curve purchase occur at settlement. No separate LP or team split."};
  const allocated=l.tPresale+l.tPool+l.tTeam+l.tProtocol;
  const team=l.tTeam>0n&&l.vest>0n&&l.state===FINALIZED?vested(l.raw,now):null;
  return {basis:"announced_base_units",allocated:String(allocated),buyers:String(l.tPresale),pool:String(l.tPool),
    team:String(l.tTeam),protocol:String(l.tProtocol),current_supply:String(mint.supply),
    team_bps:bps(l.tTeam,allocated),protocol_bps:bps(l.tProtocol,allocated),
    team_claimable:team?String(team.claimable):null,team_fully_vested_at:team?timestamp(Number(team.fullAt)):null,
    supply_change:String(BigInt(mint.supply)-allocated),
    note:"An allocation is distinct from trading access. A net supply delta cannot identify every mint or burn. Inspect authority and custody via review_fair_launch."};
}

export async function investigate(s,rpc,holderSample){
  const {l,mint,now}=s.r;
  check(s.b.frozen&&s.b.match&&!s.b.problem&&!s.b.authority&&s.prog.build===s.liveHash&&address(l.key)&&
    address(l.mint)&&address(l.launcher)&&int(s.slot)&&timestamp(now)&&Math.abs(Date.now()/1000-now)<100);
  const [ledger,holders]=await Promise.all([deposits(s,rpc),holderSample(s,rpc)]);
  const [links,issue]=await Promise.all([fundingLinks(s,ledger,rpc),issuance(s,rpc,ledger.history.announcement)]);
  return {version:1,read_only:true,cluster:"mainnet-beta",presale:l.key,program:s.prog.program,mint:l.mint,
    launcher:l.launcher,slot:s.slot,observed_at:timestamp(now),sale_sha256:s.saleHash,
    history:ledger.history,links,holders,issuance:issue,distribution:distribution(s),
    maps:{bubblemaps:mint.pending?null:"https://v2.bubblemaps.io/map?address="+l.mint+"&chain=solana",
      insightx:"https://app.insightx.network/atlas?network=sol"},
    scope:"Finalized sale plus separately indexed history. Only reconciled credited amounts have shares. Current largest accounts are sampled separately and can include pooled funds. External maps are optional links. No inference about beneficial owners. No transaction prepared."};
}
