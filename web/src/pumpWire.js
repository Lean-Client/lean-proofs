import * as LV from './launchverify.js';
import * as L from './launch.js';
import { PUMP, pumpQuote, samePump, pumpAddresses, pumpAnnounceIx, pumpFinalizeIx } from './pump.js';
import { pumpProgram, readPump } from './pumpRead.js';
export { pumpProgram, readPump, PUMP, pumpQuote };

const check=(ok,msg)=>{ if(!ok)throw Error(msg); };
const changed='The Pump.fun curve or fees changed. Refresh and review the quote again.';
export async function pumpAnnounce({read,pin,launcher,launch,params,...terms}) {
  const program=pumpProgram(pin);
  check(program,'This Pump.fun release is unavailable.');
  await LV.gate({read,pin,program});
  const p=await readPump({read,pin});
  check(samePump(params,p),changed);
  const [clock,existing]=await read([LV.CLOCK,launch]);
  const now=LV.clockTime(clock);
  check(now && !existing && (!terms.start || (terms.start>=now && terms.start-now<=2592000)),
    'Check the scheduled opening and launch address.');
  const lamports=await LV.rentOf(read,L.LAUNCH_SIZE);
  const setup=L.createAccount({from:launcher,account:launch,space:L.LAUNCH_SIZE,program,lamports});
  const ix=pumpAnnounceIx({...terms,launcher,program,launch,params:p});
  return {ixs:[setup,ix],program,mint:pumpAddresses(launch,program).mint,quote:pumpQuote(p,terms.hard)};
}
export async function pumpFinalize({read,pin,address,wallet,shown}) {
  const program=pumpProgram(pin);
  check(program,'This Pump.fun release is unavailable.');
  const r=await LV.readLaunch({read,pin,address});
  check(r.l.venue===PUMP && r.program===program && LV.phase(r.l,r.now)==='finalize',
    'The Pump.fun launch is not ready to settle.');
  LV.compare(r,shown);
  await LV.gate({read,pin,program});
  const params=await readPump({read,pin});
  check(samePump(params,r.l.pump),changed);
  const quote=pumpQuote(params,r.l.raised>r.l.hard?r.l.hard:r.l.raised);
  const ix=pumpFinalizeIx({program,launch:address,payer:wallet,params});
  return {ixs:[...L.computeBudget(520000),ix],read:r,quote};
}
