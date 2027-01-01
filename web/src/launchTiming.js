// Rendering only. The sale reader and MCP share the same decoded chain times.
import {deriveFairness,formatInterval} from "./fairness.js";

export function timingSummary(l,now) {
  const f=deriveFairness(l,now);
  const delay=formatInterval(f.notice_seconds);
  const notice=f.notice_seconds==null ? "Notice unknown" :
    f.notice_seconds===0 ? "No advance notice" : delay+" notice";
  const duration=f.scheduled_window_seconds==null ? "Unknown" : formatInterval(f.scheduled_window_seconds);
  const mode=f.allocation_mode==="first_come" ? "First come" :
    f.allocation_mode==="pro_rata" ? "Pro rata" : "Allocation unknown";
  return {...f,notice,duration,mode,delay};
}

export function timingPanel(l,now,mainnet,esc) {
  const timing=timingSummary(l,now);
  const note=timing.scheduled_window_seconds==null ? "Window unknown" : timing.duration+" scheduled";
  const detail=timing.allocation_mode==="pro_rata"?
    "No bonus for arriving first. Equal credited deposits earn equal shares, subject to rounding.":
    timing.allocation_mode==="first_come"?"Deposits stop when full. "+(l.scheduled?"Settlement waits until closing.":"The sale can settle early."):timing.early_access;
  return `<div class="lv-timing">
    <div><strong>${timing.notice}</strong><span>${note}</span></div>
    <p><b>${timing.mode}.</b> ${esc(detail)}</p>
    ${mainnet?'<button type="button" class="linkbtn" data-fl-jump="lvActivity" aria-controls="lvActivity">Inspect wallet activity ↓</button>':""}
  </div>`;
}

export function noticePreview(plan,now,firstCome) {
  const delay=plan.immediate ? 0 : plan.start-now;
  const window=plan.end-plan.start;
  if(!Number.isSafeInteger(delay) || delay<0 || !Number.isSafeInteger(window) || window<=0)return "";
  return `<div class="lv-timing">
    <div><strong>${plan.immediate?"No advance notice":"Est. notice "+formatInterval(delay)}</strong>
    <span>${formatInterval(window)} scheduled</span></div>
    <p>${plan.immediate?"People can contribute before others have time to review the terms.":
      "We recommend 24–48 hours of notice. Signing later shortens review time."}
    ${firstCome?"First come can fill in minutes, even with a long window.":"Pro rata gives everyone until the scheduled close to contribute."}</p>
  </div>`;
}
