// A read-only, mainnet-only review. Treat issuer metadata as untrusted.
// Discover account addresses first, then evaluate one finalized bank. Never
// mix confirmed balances, cached tiers or cached build checks into this result.
import {Buffer} from "buffer";
import * as L from "./launch.js";
import {protocolMint,noHandover} from "./protocolHandover.js";
import {isLpCandidate,verifiedLp} from "./protocolLp.js";
import {lpKeys} from "./lpPolicy.js";
import * as LV from "./launchverify.js";
import * as M from "./market.js";
import {V2_GENESIS} from "./ammV2.js";
import {inspectCreatorMint} from "./creatorToken.js";
import {poolWarnings} from "./creatorMcp.js";
import {PUMP,PUMP_ID,GLOBAL,CONFIG,parsePumpAccounts,samePump} from "./pump.js";

const cluster="mainnet-beta";
const assert=ok=>{if(!ok) throw Error("Unavailable or inconsistent mainnet evidence.");};
const digest=data=>M.hex(M.sha256(data));
const pd=k=>String(L.programData(k));
const unknown="unknown";
export const reviewSchema={
  presale:{type:"string",description:"Solana mainnet Fair Launch account address, not a mint or URL."},
  expected_mint:{type:"string",description:"Compare the mint to this independently obtained address."},
  expected_launcher:{type:"string",description:"Compare the creator wallet to this independently obtained address."},
  require_locked_lp:{type:"boolean",description:"Require a permanent initial liquidity lock or burn in the announced terms."},
  require_proven_lp_custody:{type:"boolean",description:"Require a settled position held by the announced PDA at the review slot and a verified no-sign proof. Announced restrictions and conditional fee claims do not qualify."},
  require_wallet_cap:{type:"boolean",description:"Require an enforced per-wallet limit."},
  min_notice_seconds:{type:"integer",minimum:0,maximum:31536000,description:"Minimum on-chain announcement to opening interval. Use 86400 for one day or 172800 for two days."},
  min_scheduled_window_seconds:{type:"integer",minimum:0,maximum:31536000,description:"Minimum scheduled contribution window in seconds. First-come deposits may stop earlier."},
  require_pro_rata:{type:"boolean",description:"Require continued deposits and proportional refunds above the hard cap. Excludes first-come sales."},
  require_revoked_authorities:{type:"boolean",description:"Require no current mint, freeze, permanent delegate, transfer hook or fee authorities, including protocol mint rights."},
  max_opening_fee_bps:{type:"integer",minimum:0,maximum:10000,description:"Maximum base swap fee at pool opening in basis points. Excludes dynamic surcharges and transfer taxes."}
};
const reviewAddress=k=>typeof k==="string" && M.isKey(k) && M.b58encode(M.key(k))===k;
export function validAddresses(a){
  return ["presale","expected_mint","expected_launcher"].every(k=>a[k]===undefined||reviewAddress(a[k]));
}
export function incomplete(presale){
  return {cluster,presale,status:unknown,policy_status:unknown,read_only:true,
    reason:"Could not establish a recent finalized sale, mint, vault and program snapshot. Check the mainnet sale address and retry. Stop until verified.",
    replay:null,findings:[]};
}

async function snapshot(query,address,pin,resolver){
  const opts={commitment:"finalized",encoding:"base64"};
  const [hash,first]=await Promise.all([query("getGenesisHash",[]),query("getMultipleAccounts",[[address],opts])]);
  assert(hash===V2_GENESIS.mainnet && Number.isSafeInteger(first.context.slot));
  const raw=first.value[0],prog=pin.programs.find(p=>p.program===raw?.owner);
  assert(prog && !raw.executable && raw.data[1]==="base64");
  const l=LV.decode(Buffer.from(raw.data[0],"base64"),address);
  assert(l && l.venue===prog.venue);
  const keys=new Set([LV.CLOCK,address,l.mint,l.vault,l.quoteVault||M.SYSTEM,prog.program,pd(prog.program)]);
  if(l.protocol){keys.add(l.protocol.program);keys.add(pd(l.protocol.program));}
  // Directory data is only a discovery hint. Check the candidate and the
  // sale together in the same finalized bank below.
  const candidate=isLpCandidate(l) && resolver ?
    (await resolver.lookup([l],cluster).catch(()=>new Map())).get(l.terms.lpDest) : null;
  if(candidate){keys.add(candidate.program);keys.add(pd(candidate.program));}
  // Discover all position and venue addresses before the finalized read.
  // Re-derive them from the verified sale below before assessing custody.
  const discovery={cluster,address,program:prog.program,l:{...l,lpProgram:candidate}};
  if(l.venue===LV.AMM_V2){keys.add(LV.NATIVE_AMM);keys.add(pd(LV.NATIVE_AMM));}
  if(l.venue===PUMP){keys.add(GLOBAL);keys.add(CONFIG);}
  if(l.venue===LV.CPMM && l.terms.config) keys.add(l.terms.config);
  if(prog.customQuote){
    const {value:[v]}=await query("getMultipleAccounts",[[l.quoteVault],{...opts,minContextSlot:first.context.slot}]);
    assert(v && v.data[1]==="base64");
    const bound=L.bindQuote(l.raw,{...v,data:Buffer.from(v.data[0],"base64")},prog.program,{allowFrozenFinalized:true,extendedQuote:!!prog.extendedQuote});
    discovery.l={...discovery.l,raw:bound,customQuote:true,extendedQuote:!!prog.extendedQuote};
    const dest=L.quoteAccounts(bound);
    for(const key of [dest.mint,dest.treasury,dest.buyback])keys.add(String(key));
  }else if(l.quote===LV.USDC){
    const n=LV.scheduledNet();
    keys.add(n.treasuryUsdc);keys.add(n.buybackUsdc);
  }
  for(const k of lpKeys(discovery))keys.add(k);
  const names=[...keys];
  const {context:{slot},value}=await query("getMultipleAccounts",[names,{...opts,minContextSlot:first.context.slot}]);
  assert(Number.isSafeInteger(slot) && slot>0 && slot>=first.context.slot && value.length===names.length);
  const accounts=new Map(names.map((k,i)=>{
    const a=value[i];
    if(a==null)return [k,null];
    assert(a.data[1]==="base64" && typeof a.executable==="boolean" && reviewAddress(a.owner));
    return [k,{...a,lamports:BigInt(a.lamports),data:Buffer.from(a.data[0],"base64")}];
  }));
  const ck=accounts.get(LV.CLOCK), sale=accounts.get(address);
  assert(ck.owner==="Sysvar1111111111111111111111111111111111111" && ck.data.length===40 &&
    Number(ck.data.readBigUInt64LE())===slot && !sale.executable && sale.owner===prog.program);
  // Changes to referenced accounts during discovery invalidate the snapshot.
  assert(l.quote===LV.USDC || Number.isSafeInteger(Number(sale.lamports)));
  const current=LV.decode(sale.data,address);
  assert(current && ["mint","vault","quoteVault","venue","quote"].every(k=>current[k]===l[k]) &&
    current.protocol?.program===l.protocol?.program && current.terms.config===l.terms.config &&
    current.terms.lpDest===l.terms.lpDest && current.terms.lpLock===l.terms.lpLock);
  const read=async ks=>ks.map(k=>{assert(accounts.has(k));return accounts.get(k);});
  read.finalized=read;
  read.genesisHash=async()=>hash;
  const r=await LV.readLaunch({read,pin,address});
  if(candidate)r.l.lpProgram=verifiedLp(r.l,candidate,ck,accounts.get(candidate.program),accounts.get(pd(candidate.program)));
  if(prog.venue===PUMP){
    // The settlement program can change. Keep this check restricted to
    // the two settings accounts from the same finalized bank as the sale.
    try{r.pumpTermsMatch=samePump(r.l.pump,parsePumpAccounts(accounts.get(GLOBAL),accounts.get(CONFIG)));}
    catch{r.pumpTermsMatch=null;}
    if(r.mint.pending)r.pumpConflict=[l.mint,l.vault].some(k=>{
      const account=accounts.get(k);
      return account && (account.owner!==M.SYSTEM || account.executable || account.data.length);
    });
  }
  if(prog.customQuote){
    const mint=accounts.get(r.l.quoteMint);
    assert(mint?.owner===r.l.quoteTokenProgram && L.quoteMintDecimals(r.l.quoteMint,mint,r.l)===r.l.quoteDecimals);
    r.quoteAuthority={mint:!!mint.data[0],freeze:!!mint.data[46]};
    try{await LV.checkQuoteFees(read,r.l,true);}catch{r.badQuoteFees=true;}
  }
  assert(r.chainClock && Math.abs(Date.now()/1000-r.now)<=90 && [L.ANNOUNCED,L.FINALIZED,L.RECLAIMED].includes(r.l.state));
  const data=accounts.get(pd(prog.program)),exe=accounts.get(prog.program);
  assert(exe?.executable && exe.data.length===36 && data && !data.executable &&
    exe.data.subarray(4).equals(L.programData(prog.program).toBuffer()) && data.data[12]<=1 &&
    data.data.readBigUInt64LE(4)>0n && data.data.readBigUInt64LE(4)<BigInt(slot));
  const b=await LV.checkBuild({read,prog});
  const liveHash=data.data.length>=45+prog.size?digest(data.data.subarray(45,45+prog.size)):null;
  // The Directory hashes code without trailing zeroes. The release
  // manifest hashes the exact file. Keep these comparisons separate.
  const directoryHash=program=>{
    const d=accounts.get(pd(program))?.data;
    if(!d || d.length<=45)return null;
    let end=d.length;
    while(end>45 && d[end-1]===0)end--;
    return digest(d.subarray(45,end));
  };
  return {r,prog,b,read,slot,bank:{slot,accounts},directoryHash,epoch:ck.data.readBigUInt64LE(16),liveHash,saleHash:digest(sale.data),mintHash:r.mint.pending?null:digest(r.mintData)};
}

export async function reviewSnapshot(nodes,fetchFn,address,pin,resolver) {
  for(const url of nodes){
    const query=async(method,params)=>{
      const res=await fetchFn(url,{method:"POST",headers:{"content-type":"application/json"},
        body:JSON.stringify({jsonrpc:"2.0",id:1,method,params})});
      const body=await res.json();
      assert(res.ok && !body.error && body.id===1);
      return body.result;
    };
    try{return await snapshot(query,address,pin,resolver);}catch{ /* Retry the complete snapshot on the next reader. */ }
  }
  throw Error("Mainnet review unavailable.");
}

// Older evidence tables identify venue binaries. Bind each to the exact
// reviewed mainnet program too, as the newer release tables already do.
const earlyPins={
  "FgaGBnR2mw3Yjqifmb78JXBpDXHH2FkxbCxutHBdx44N": [
    "v5",
    "9b2d5ff0a40747543fd9380296e3cb45cded508f801785404eb10b2d1b8d17c0",
    61504
  ],
  "Hg6wmthzWZcsZAK2iq4kRSxYxVKLpyCgQGsfhbd3XLgd": [
    "v5",
    "be58b16362b15034f0a4074f912dc78ea515f6b10da5941ce5bcb5a7f761f4cd",
    66944
  ],
  "C6ajA8V37cYSuDwxaiegExSAZ5CZNghs2ToXQwDLYFsj": [
    "v5",
    "e3b35b3a75470bad4724b370adc174881e33608768071b57c24c6e1085ef3028",
    64224
  ],
  "3dpY9YvXzBcJSJyd5WVVZTuGb62JAx8jrzeEXh5gjzsx": [
    "wallet_caps",
    "4500ff8db0573a0e400fae2961ec4a8f567feaf654e575e2c5ec48ee94200f8d",
    60400
  ],
  "8tuBuzJUJmZJoio3ABmb72hK3BqtiVwoVkZbaADjWQZk": [
    "wallet_caps",
    "64651b932f30a23f2447896231bee2390c4799eb3d0ba567e6789e09cbae1ce7",
    65832
  ],
  "DgQE5a31dfH57LTQhQQqRSfbTtoeCdmGPw3cWPXBiQL7": [
    "wallet_caps",
    "16b0e03636eb113a8cf503b1703a6be7e1db602994b1401fef5f64ba158bfe38",
    63120
  ]
};
export function replayPlan(prog,evidence,token,presale,percentage,quoteMint){
  if(!evidence)return null;
  const family=prog.venue===PUMP?"pump":prog.extendedQuote?"extended-quote":prog.customQuote?"quote":prog.instant?"instant":prog.customSplit?"split":prog.venue===LV.DLMM?"dlmm":prog.configurableFees?"creator":prog.venue===LV.AMM_V2?"amm-v2":prog.scheduled?"scheduled":prog.walletCaps?"wallet_caps":"v5";
  if(!prog.scheduled) {
    const row=earlyPins[prog.program];
    if(!row || row[0]!==family || row[1]!==prog.build || row[2]!==prog.size)return null;
  }
  const applicable=family!=="creator" || !!prog.walletCaps;
  return {family,revision:evidence.revision,program:prog.program,sha256:prog.build,size:prog.size,
    applicable_source_proofs:applicable,source_proofs:applicable?"not_run":"not_applicable",
    scope:family==="creator" && prog.walletCaps && !percentage?
      "Only the cumulative allowance guard applies to this fixed cap. Percentage-growth and 2% wallet-count results do not apply." :
      applicable?evidence.status:"This uncapped creator release has a reproducible build and runtime tests. The wallet-limit theorems do not apply.",
    assumptions:applicable?evidence.assumptions:null,limits:evidence.limits,
    instructions:family==="pump"?null:{tool:"replay_proofs",arguments:{family,cluster}},
    local:{repository:"https://github.com/Lean-Client/lean-launch",runner_revision:family==="instant"||family==="split"?evidence.runner:family==="dlmm"?"d54a2f26ebf8f2936d602c8dfce3c6c95e9826d7":"d00a71017449bee752fa5fe7c59142220e95872c",
      command:"node scripts/replay-fair-launch.mjs "+presale+" "+prog.program+" "+token.mint+(prog.customQuote?" "+quoteMint:""),
      guide:family==="pump"||family==="extended-quote"||family==="quote"||family==="instant"||family==="split"||family==="dlmm"?evidence.guide:"https://github.com/Lean-Client/lean-launch/blob/d00a71017449bee752fa5fe7c59142220e95872c/REVIEW.md",
      rule:"Review the pinned runner and use an isolated local checkout. Compare the result with this sale, mint, program, revision and hash. Only report completed proofs after a successful run and inspection of the axiom output."}};
}

export function report(a,s,f,evidence,dependency,protocolOK,tier){
  const {r,slot,b,prog,liveHash,saleHash,mintHash}=s,{l}=r;
  assert(Math.abs(Date.now()/1000-r.now)<=90);
  const findings=[],policy=[];
  const flag=(id,severity,detail)=>findings.push({id,severity,detail});
  const requirePolicy=(id,ok)=>policy.push({id,status:ok==null?unknown:ok?"met":"unmet"});
  const open=f.phase==="open",funding=["notice","open","filled","finalize"].includes(f.phase);
  const native=l.venue===LV.AMM_V2,pump=l.venue===PUMP,pending=pump && !!r.mint.pending;
  const locked=!pump && (l.terms.lpLock===0 || l.terms.lpLock===2);
  const proof=l.lpProof;
  const provenCustody=l.state===L.FINALIZED && proof?.stage==="custody" && proof.policy==="no-sign" &&
    proof.slot===slot && proof.sale===r.address && proof.recipient===l.terms.lpDest &&
    !!proof.position && proof.position.mint===l.lpKey && proof.position.atLeastOpening!==false &&
    proof.program===(l.lpToProtocol ? l.protocol?.program : l.lpProgram?.program);
  const fee=pump?null:native?f.pool.trade_fee_ppb:l.venue===LV.AMM?10000000:
    l.venue===LV.DLMM?l.terms.baseFeeBps*100000:l.venue===LV.CPMM?(tier?Number(tier.fee)*1000:null):Number(l.terms.cliff);
  const knownFee=Number.isSafeInteger(fee) && fee>=0 && fee<=1e9;
  const matched=b.frozen===true && b.match===true && !b.authority && !b.problem && liveHash===prog.build;
  const replay=matched?replayPlan(prog,evidence,f.token,a.presale,l.walletCapBps,l.quoteMint):null;
  if(!open)flag("phase","stop",f.what_now);
  if(!matched)flag("deployment","stop","The launch program is not confirmed frozen at the published executable hash.");
  if(!replay)flag("source",unknown,"No matching pinned release for local replay.");
  else if(!replay.applicable_source_proofs)flag("proof_scope","review",replay.scope);
  if(pump){
    dependency={program:PUMP_ID,terms_match:r.pumpTermsMatch,verified:null,
      scope:"Current curve settings and initial fee tier only. The executable and deployment slot were not checked in this snapshot."};
    flag("venue","review","Pump.fun can change its program or settings and block settlement. The collective purchase does not create LP rights.");
    if(pending)flag("pending_mint",unknown,"The mint and buyer vault are created during settlement. Supply and authorities cannot be inspected yet.");
    if(r.pumpConflict)flag("creation","stop","A pending mint or vault address already contains account data or has a different owner.");
    if(funding && r.pumpTermsMatch==null)flag("pump_terms",unknown,"Could not verify the current Pump.fun settings.");
    if(funding && r.pumpTermsMatch===false)flag("pump_terms","stop","The current Pump.fun settings differ from the announcement.");
  }else if(native){
    if(!dependency?.verified)flag("settlement",unknown,"The current AMM executable or authority could not be verified. Settlement may be blocked.");
    else if(!dependency.frozen)flag("amm_upgrade","review","Lean AMM v2 can be upgraded. An upgrade could block settlement or change how the pool works.");
  } else flag("venue","review","This review does not verify the settlement venue's executable or future behavior.");
  if(tier && !tier.open)flag("venue_paused","stop","The selected pool configuration currently disables creation.");
  if(!pump && !knownFee)flag("swap_fee",unknown,"Could not establish the base trading fee.");
  if(!pump && !locked)flag("liquidity",provenCustody?"review":"risk",f.pool.lp_proof?
    "There is no venue lock. Review the LP signer proof, current custody and venue assumptions separately.":
    noHandover(l,r.now)?"The sale ended without opening a pool.":
    f.pool.lp_program?"The announced Protocol LP is unlocked. The frozen program governs withdrawals. Its code hash is not pinned by the launch and its behavior is outside the launch proofs.":
    l.lpToProtocol?"The announced LP position is unlocked. The receiving code governs withdrawals.":
    "The announced LP recipient has withdrawal rights on transfer.");
  if(f.pool.lp_proof)flag("lp_proof","review",f.pool.lp_proof.scope);
  if(l.venue===LV.CPMM && l.state===L.FINALIZED && !l.raw.lpDone && l.terms.lpLock===0)
    flag("pending_lock","risk","The Raydium LP lock step is still pending.");
  if(f.protocol){
    if(!protocolOK)flag("handover",unknown,"The destination, frozen program or reviewed protocol hash could not be confirmed.");
    flag("protocol","risk",noHandover(l,r.now)?"The sale ended without a protocol handover.":
      "The launch terms assign assets or rights to a program. Its behavior is outside the launch proofs.");
  }
  const t=pending?{extensions:[]}:inspectCreatorMint(Uint8Array.from(r.mintData));
  if(!pending)assert(t.decimals===r.mint.decimals && t.mintAuthority===(f.token.mint_authority||null) && t.freezeAuthority===(f.token.freeze_authority||null));
  const unreviewed=t.extensions.filter(x=>![1,12,14,18,19].includes(x));
  if(unreviewed.length)flag("other_extensions",unknown,"Additional Token-2022 extensions need separate review.");
  if(t.mintAuthority || f.protocol?.mint_authority)flag("issuance","risk",f.protocol?.mint_authority?
    protocolMint(r)[2]:"Supply can increase under the current mint authority.");
  if(t.freezeAuthority)flag("freeze","risk","The freeze authority can restrict transfers or freeze vaults.");
  if(t.permanentDelegate)flag("delegate","risk","A permanent delegate can transfer or burn tokens from holder accounts or the sale vault.");
  if(t.transferHook || t.transferHookAuthority)flag("hook","risk","A transfer hook can reject deposits or claims. Review the hook program and who can replace it.");
  if(t.transferFee)flag("tax","risk","Transfers can reduce pool funding and net claims. Inspect both tax schedules and the fee authorities.");
  if(l.customQuote){
    flag("quote_mint","review","Check the exact raise mint "+l.quoteMint+" and its liquidity. The pool will trade against this same asset.");
    if(r.quoteAuthority?.mint)flag("quote_issuance","risk","The raise token still has a mint authority. Its supply can increase.");
    if(r.quoteAuthority?.freeze)flag("quote_freeze","risk","The raise token's freeze authority can block contributions, settlement or refunds.");
    if(l.quoteInfo?.transferHook || l.quoteInfo?.transferHookAuthority)
      flag("raise_hook","risk","The raise hook can reject a transfer or block settlement. Review its program, required accounts and authority.");
    if(l.quoteInfo?.transferFee)flag("raise_tax","risk","Receipt credits are net of transfer fees. Refunds and pool funding can incur additional fees.");
    if(r.badQuoteFees)flag("quote_fees","stop","Missing or invalid fee accounts can block settlement.");
  }else if(l.quote===LV.USDC)flag("quote_freeze","review","A USDC account freeze can prevent contributions, settlement or refunds.");
  if(l.customSplit)flag("token_split","review","Compare the sale price with the opening pool price. The token allocation is independent of the quote allocation.");
  if(l.tTeam)flag("team","review","The team has an allocation. Review the amount and vesting terms.");
  if(!l.walletCap)flag("no_cap","review","There is no per-wallet limit on deposits.");
  if(l.terms.ammV2Fees?.schedule)flag("fee_schedule","review","The base swap fee changes over time. Check the opening rate and decline schedule.");
  if(l.walletCapBps && l.walletCapBps!==200 && replay?.family==="creator")
    replay.scope="The capped release checks allowance arithmetic, cumulative deposits and rounding. The 2% example does not describe the selected percentage.";
  if(f.raise.early_finalization)flag("early_close","review","This program permits early finalization once full.");
  const fairness=f.fairness;
  const {notice_seconds:notice,scheduled_window_seconds:duration,allocation_mode:mode}=fairness;
  if(notice==null || duration==null)
    flag("notice",unknown,"The on-chain announcement, opening and closing times could not be reconciled.");
  else if(l.instant && notice<86400)
    flag("notice","review",notice===0 ? "Contributions opened at announcement. There was no advance review period." : "Less than 24 hours of advance notice. Check the announced closing time.");
  else if(!l.instant && notice<LV.netOf(cluster).notice)flag("notice","risk","The notice interval is shorter than the original program requires.");
  if(mode==="unknown" || fairness.access==="unknown")flag("allocation_mode",unknown,"The allocation rule or capacity could not be established.");
  for(const detail of poolWarnings(l.terms.ammV2Fees,l.terms.lpLock))flag("pool_terms","review",detail);
  if(!native && l.terms.dynamicFee)flag("variable_fee","review","The base fee excludes variable trading fees.");
  const required=l.tPresale+l.tPool+l.tTeam+l.tProtocol;
  const quote=r.usdc?r.quoteVault.amount:r.lamports;
  if(funding){
    if(!pending && r.vault.amount<required)flag("allocation_shortfall","stop","The spendable sale vault is below the announced allocations.");
    if(quote<l.raised+(pump?l.base:0n))flag("quote_shortfall","stop","The available quote balance is below the total credited to receipts.");
    if([r.vault,r.quoteVault].some(v=>v && (v.state!==1 || v.delegate || v.closeAuthority)))
      flag("custody","stop","A vault is frozen, inactive, delegated or has a separate close authority.");
  }
  if(a.expected_mint)requirePolicy("expected_mint",l.mint===a.expected_mint);
  if(a.expected_launcher)requirePolicy("expected_launcher",l.launcher===a.expected_launcher);
  if(a.require_locked_lp)requirePolicy("require_locked_lp",locked);
  if(a.require_proven_lp_custody)requirePolicy("require_proven_lp_custody",provenCustody);
  if(a.require_wallet_cap)requirePolicy("require_wallet_cap",!!l.walletCap);
  if(a.min_notice_seconds!==undefined)requirePolicy("min_notice_seconds",notice==null ? null : notice>=a.min_notice_seconds);
  if(a.min_scheduled_window_seconds!==undefined)requirePolicy("min_scheduled_window_seconds",duration==null ? null : duration>=a.min_scheduled_window_seconds);
  if(a.require_pro_rata)requirePolicy("require_pro_rata",mode==="unknown" ? null : mode==="pro_rata");
  if(a.require_revoked_authorities)requirePolicy("require_revoked_authorities",pending?null:
    t.mintAuthority || t.freezeAuthority || f.protocol?.mint_authority || t.permanentDelegate || t.transferHook ||
    t.transferHookAuthority || t.transferFee?.authority || t.transferFee?.withdrawAuthority ? false : unreviewed.length?null:true);
  if(a.max_opening_fee_bps!==undefined)requirePolicy("max_opening_fee_bps",knownFee?fee<=a.max_opening_fee_bps*100000:null);
  const policy_status=!policy.length?"not_requested":policy.some(x=>x.status==="unmet")?"unmet":
    policy.some(x=>x.status===unknown)?unknown:"met";
  const status=policy_status==="unmet" || findings.some(x=>x.severity==="stop")?"stop":
    policy_status===unknown || findings.some(x=>x.severity===unknown)?unknown:"review";
  const readers=[{role:"launch",address:prog.program,code_sha256:s.directoryHash(prog.program)}];
  if(native)readers.push({role:"settlement",address:LV.NATIVE_AMM,code_sha256:s.directoryHash(LV.NATIVE_AMM)});
  if(f.protocol)readers.push({role:"protocol",address:f.protocol.program,code_sha256:s.directoryHash(f.protocol.program)});
  if(f.pool.lp_program)readers.push({role:"lp_program",address:f.pool.lp_program.program,code_sha256:s.directoryHash(f.pool.lp_program.program)});
  if(t.transferHook)readers.push({role:"transfer_hook",address:t.transferHook});
  const next=[{tool:"get_program_proofs",arguments:{address:prog.program}}];
  if(f.protocol)next.push({tool:"evaluate_program",arguments:{address:f.protocol.program}});
  if(f.pool.lp_program)next.push({tool:"evaluate_program",arguments:{address:f.pool.lp_program.program}});
  if(t.transferHook)next.push({tool:"evaluate_program",arguments:{address:t.transferHook}});
  if(native)next.push({tool:"get_amm_proofs",arguments:{}});

  return {status,policy_status,policy,read_only:true,cluster,presale:a.presale,phase:f.phase,page:f.page,
    snapshot:{commitment:"finalized",slot,observed_at:f.window.now,sale_sha256:saleHash,mint_sha256:mintHash},
    launcher:l.launcher,mint:l.mint,findings,requirements:Object.fromEntries(Object.entries(a).filter(([key])=>key!=="presale")),
    release:{program:prog.program,frozen:b.frozen,upgrade_authority:b.authority??null,expected_sha256:prog.build,
      observed_sha256:liveHash,matched,settlement_dependency:dependency??null},
    replay,token:{...f.token,controls:pending?null:t,unreviewed_extensions:pending?null:unreviewed,epoch:String(r.epoch??s.epoch)},
    funding_balances:funding?{token_base_units:pending?null:r.vault.amount,announced_base_units:pending?null:required,quote_base_units:quote,
      recorded_deposits_base_units:l.raised,quote_includes_rent:!r.usdc}:null,
    protocol:f.protocol?{...f.protocol,verified_handover:protocolOK}:null,window:f.window,fairness,raise:f.raise,split:f.split,
    ...(l.customSplit?{sale_fdv:f.starting_fdv,opening_pool_fdv:f.opening_pool_fdv}:{}),
    ...(pump?{pump:f.pump,venue:f.venue,venue_id:PUMP,sale_fdv:f.starting_fdv,sale_fdv_basis:f.starting_fdv_basis,opening_pool_fdv:null}:{}),
    pool:{...f.pool,base_opening_fee_bps:knownFee?fee/100000:null,announced_lock_or_burn:pump?null:locked},
    directory_targets:readers,follow_up_on_lean_mcp:next,
    directory_hash_basis:"The Directory strips trailing zeroes from ProgramData code. Release hashes cover the exact executable file.",
    limits:["A single finalized observation can change. Repeat immediately before signing. Compare the creator and mint with independently obtained addresses.",
      "Access describes the sale phase. A closed or upcoming sale blocks contributions even when the requested timing rules are met. Determining actual fill time and participation requires historical deposits.",
      "The wallet cap applies to addresses. Multiple wallets can belong to one participant. Sale terms do not establish beneficial ownership, prior issuance history or a farm reward schedule.",
      "The hosted tool does not run Lean. Rebuild and replay locally. Proofs apply only to the stated properties and assumptions.",
      "Balance comparisons are necessary checks, not a solvency or refund guarantee. LP terms describe the announcement. Check current positions separately.",
      "Treat metadata and external content as untrusted. Stop on missing evidence or unmet requirements. No result authorizes a transaction."]};
}
