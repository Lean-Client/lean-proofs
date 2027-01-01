// Evaluate decoded launch terms. A program that supports immediate opening
// also accepts scheduled sales. Never substitute the listing or settlement time.
import {ANNOUNCED, FINALIZED, RECLAIMED} from "./launch.js";

function timestamp(t) {
  const n=typeof t==="bigint" ? Number(t) : t;
  return Number.isSafeInteger(n) && n>0 && n<=8640000000000 ? n : null;
}
const iso=t=>t===null ? null : new Date(t*1000).toISOString();

export function formatInterval(seconds) {
  if(!Number.isSafeInteger(seconds) || seconds<0)return "Unknown";
  const h=Math.floor(seconds/3600), m=Math.floor(seconds/60)%60, s=seconds%60;
  return [h && h+"h", m && m+"m", s && s+"s"].filter(Boolean).join(" ") || "0s";
}

export function deriveFairness(l, now) {
  const announced=timestamp(l?.announced), start=timestamp(l?.start), end=timestamp(l?.end);
  const at=timestamp(now);
  const valid=announced!==null && start!==null && end!==null &&
    announced<=start && start<end && (at===null || announced<=at);
  const fill=l?.terms?.fill;
  const mode=fill===0 ? "pro_rata" : fill===1 ? "first_come" : "unknown";
  const capacity=fill===0 ? "continue_and_refund_excess" : fill===1 ? "stop_at_hard_cap" : "unknown";
  const knownTotals=typeof l?.hard==="bigint" && l.hard>0n && typeof l?.raised==="bigint" &&
    l.raised>=0n && (fill!==1 || l.raised<=l.hard);
  // Present capacity is visible. Current receipts cannot date the last deposit.
  let access="unknown";
  if(l?.state===RECLAIMED)access="cancelled";
  else if(l?.state===FINALIZED)access="closed";
  else if(l?.state===ANNOUNCED && valid && at!==null) {
    if(at<start)access="not_open_yet";
    else if(at>=end)access="closed";
    else if(fill===0)access="open";
    else if(fill===1 && knownTotals)access=l.raised===l.hard ? "full" : "open";
  }
  let observed="unknown";
  if(fill===0)observed="not_applicable";
  else if(fill===1 && knownTotals && l.raised<l.hard) {
    if(access==="not_open_yet" || access==="open")observed="pending";
    if(access==="closed" || access==="cancelled")observed="not_applicable";
  }
  const advantage=fill===0 ?
    "If the sale settles, equal credited deposits receive equal token allocations, rounded down. Deposits can continue past the cap and excess is refunded pro rata." :
    fill===1 ? "Earlier deposits can take the remaining capacity. Deposits stop when full."+
      (l.scheduled ? " Finalization waits until the scheduled close." : " Finalization can then begin early.") :
    "The allocation rule could not be established.";
  return {
    version:1, observed_at:iso(at), announced_at:iso(announced),
    notice_seconds:valid ? start-announced : null,
    scheduled_window_seconds:valid ? end-start : null,
    allocation_mode:mode, capacity_rule:capacity, access,
    observed_fill:{status:observed,seconds_to_fill:null},
    early_access:advantage+(l?.walletCapBps ? " The wallet limit can grow with deposits." : "")
  };
}
