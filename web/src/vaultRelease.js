// Public identifiers only. Enrollment requires a reviewed source release.
// No URL parameter, wallet, local storage or API response can turn it on.
import { FIRST, firstVault } from "./firstVault.js";
import * as M from "./market.js";

export const ACTIVE_VAULT = null;

export function resolveVault(value,archiveApi) {
  if (value===null) return null;
  const invalid=()=>{ throw Error("Invalid external SOL vault release."); };
  if (!value || value.cluster!=="mainnet-beta" ||
    Object.keys(value).sort().join(",")!=="api,checker,cluster,config,envHash,market,post,receipt") invalid();
  const keys=[value.market,value.config,value.receipt,value.checker];
  if (new Set(keys).size!==4 || !keys.every(k=>typeof k==="string" && k.length<=44 && k!==M.SYSTEM && M.isKey(k))) invalid();
  const api=new URL(value.api);
  if (api.protocol!=="https:" || api.origin!==value.api || api.origin===archiveApi || api.port ||
    !/^([a-z0-9-]+\.)+[a-z]{2,}$/.test(api.hostname) ||
    /\.(localhost|local|internal|test)$/.test(api.hostname)) invalid();
  if (typeof value.post!=="string" || !/^[1-9A-HJ-NP-Za-km-z]{64,88}$/.test(value.post) ||
      M.b58decode(value.post).length!==64 || !M.b58decode(value.post).some(Boolean)) invalid();
  const {address}=firstVault(value.market,value.config,value.envHash);
  return Object.freeze({...value,bounty:address});
}

// The original devnet market stays browsable for practice. Only the new
// mainnet API has a path to an executable submission.
export function routeTools(archive,release,active) {
  if (!release) return archive;
  return {list:()=>active.list(),call(name,args){
    const historical=name==="list_practice" ||
      (["get_statement","get_bounty","get_submission"].includes(name) && args?.bounty!==release.bounty);
    return (historical?archive:active).call(name,args);
  }};
}

export function publicPin(release) {
  return {market:release.market,config:release.config,mint:FIRST.leanMint};
}
