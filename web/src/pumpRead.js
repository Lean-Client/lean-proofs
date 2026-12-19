import { PUMP, PUMP_DATA, PUMP_SLOT, GLOBAL, CONFIG, parsePumpAccounts } from './pump.js';
import { pumpBuild } from './pumpBuild.js';

export function pumpProgram(pin) {
  if(!pumpBuild || pin?.cluster!=='mainnet-beta')return null;
  const p=pin.programs?.find(x=>x.venue===PUMP && x.program===pumpBuild.program &&
    x.build===pumpBuild.build && x.size===pumpBuild.size && x.scheduled && x.instant);
  return p?.program ?? null;
}
export async function readPump({read,pin}) {
  if(!pumpProgram(pin))throw Error('Pump.fun settlement is unavailable on this network.');
  const [[g,f],[pd]]=await Promise.all([
    (read.finalized||read)([GLOBAL,CONFIG]),(read.programHeader||read.finalized||read)([PUMP_DATA])
  ]);
  if(!pd || pd.executable || pd.owner!=='BPFLoaderUpgradeab1e11111111111111111111111' ||
     pd.data.length<12 || pd.data[0]!==3 || pd.data.slice(1,4).some(Boolean) ||
     new DataView(Uint8Array.from(pd.data.slice(0,12)).buffer).getBigUint64(4,true)!==PUMP_SLOT)
    throw Error('The Pump.fun program changed. The original refund deadline still applies.');
  const p=parsePumpAccounts(g,f);
  const [recipient]=await read([p.buyback]);
  if(!recipient || recipient.executable || BigInt(recipient.lamports)<=0n)
    throw Error('Could not verify the Pump.fun fee account.');
  return p;
}

export function pumpSourceFor(pin,program,facts) {
  if(!program || pumpProgram(pin)!==program || facts?.frozen!==true || facts?.match!==true ||
      facts.problem || facts.authority || !/^[0-9a-f]{40}$/.test(pumpBuild?.revision))return null;
  return {revision:pumpBuild.revision,scheduled:true,
    guide:"https://github.com/Lean-Client/lean-launch/blob/"+pumpBuild.revision+"/PUMP.md",
    status:"Lean source proofs cover the purchase calculation, fee split and proportional payout bounds.",
    assumptions:"The bounds assume valid recorded deposits and sufficient stack space.",
    limits:"The proofs exclude receipt history, deployed bytecode and external programs including Pump.fun."};
}
