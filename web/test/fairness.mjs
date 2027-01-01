import assert from "node:assert/strict";
import {deriveFairness,formatInterval} from "../src/fairness.js";
import {ANNOUNCED,FINALIZED,RECLAIMED} from "../src/launch.js";

const t=1800000000;
const terms={state:ANNOUNCED, start:t, end:t+86400, announced:t-86400, scheduled:true,
  hard:100n, raised:30n, terms:{fill:0}};
const check=(patch,now=t)=>deriveFairness({...terms,...patch},now);
for(const seconds of [0,86399,86400,86401,172799,172800]){
  const result=check({instant:true,announced:BigInt(t-seconds)});
  assert.equal(result.notice_seconds,seconds);
  assert.equal(result.scheduled_window_seconds,86400);
  assert.equal(result.access,"open");
}
assert.equal(formatInterval(0),"0s");
assert.equal(formatInterval(86399),"23h 59m 59s");
assert.equal(formatInterval(88080),"24h 28m");
assert.equal(formatInterval(null),"Unknown");
assert.equal(check({end:t+30}).scheduled_window_seconds,30);
assert.equal(check({announced:t},BigInt(t)).observed_at,new Date(t*1000).toISOString());
assert.equal(check({announced:t},BigInt(t)).announced_at,new Date(t*1000).toISOString());
assert.equal(check({},t-1).access,"not_open_yet");
assert.equal(check({},t+86400).access,"closed");
assert.equal(check({state:FINALIZED}).access,"closed");
assert.equal(check({state:RECLAIMED}).access,"cancelled");
assert.equal(check({},null).access,"unknown");
assert.equal(check({},null).observed_at,null);
for(const patch of [{announced:0},{announced:t+1},{start:undefined},{end:t},{end:2n**63n},{start:t+0.5}]){
  const row=check(patch);
  assert.equal(row.notice_seconds,null);
  assert.equal(row.scheduled_window_seconds,null);
  assert.equal(row.access,"unknown");
}
assert.equal(check({terms:{fill:2}}).allocation_mode,"unknown");
assert.equal(check({terms:null}).capacity_rule,"unknown");
const oversubscribed=check({raised:200n,walletCapBps:200});
assert.equal(oversubscribed.access,"open");
assert.equal(oversubscribed.allocation_mode,"pro_rata");
assert.equal(oversubscribed.observed_fill.status,"not_applicable");
assert.match(oversubscribed.early_access,/wallet limit can grow/);
const first={terms:{fill:1}};
assert.equal(check(first).observed_fill.status,"pending");
assert.equal(check(first,t+86400).observed_fill.status,"not_applicable");
assert.equal(check({...first,raised:undefined}).access,"unknown");
const full={...first,raised:100n};
assert.equal(check(full).access,"full");
assert.equal(check(full).capacity_rule,"stop_at_hard_cap");
assert.match(check(full).early_access,/waits until/);
assert.match(check({...full,scheduled:false}).early_access,/begin early/);
for(const data of [check(full),check({...full,state:FINALIZED},t+90000)]){
  assert.deepEqual(data.observed_fill,{status:"unknown",seconds_to_fill:null});
}
console.log("Fair Launch notice, scheduled duration, allocation and access checks passed");
