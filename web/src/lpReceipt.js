// The caller derives both hashes from the frozen deployment, LP destination
// and trusted statement template. Never learn those hashes from a listing.
import { receipt } from "./freeProof.js";
import { proofAccounts, validAddress } from "./sponsor.js";
import { ACTIVE_VAULT as release } from "./vaultRelease.js";
import { SYSTEM } from "./market.js";

const accepted = t => ["leanchecker","nanoda","compare"].every(k=>t?.[k]==="accept");
const sites = ["https://leanclient.app", "https://launch.leanclient.app"];
const hash = h => typeof h === "string" && /^[0-9a-f]{64}$/.test(h) && !/^0+$/.test(h);
const envelope = s => typeof s?.record === "string" && s.record.length <= 65536 &&
  typeof s.signature === "string" && s.signature.length <= 128;

// Limit decoded bytes too, even if a proxy compressed the response.
async function get(fetcher, url, signal) {
  const r = await fetcher(url, {signal, redirect:"error", credentials:"omit", cache:"no-store",
    referrerPolicy:"no-referrer"});
  const limit = 1 << 20;
  if (r.status !== 200 || r.redirected || (r.url && r.url !== url) ||
      !/^application\/json(?:;|$)/i.test(r.headers.get("content-type") || "") ||
      Number(r.headers.get("content-length")) > limit) {
    r.body?.cancel().catch(()=>{});
    return null;
  }
  const stream = r.body.getReader(), decoder = new TextDecoder("utf-8", {fatal:true});
  let size = 0, text = "";
  try {
    while (!signal.aborted) {
      const {done, value} = await stream.read();
      if (done) return JSON.parse(text + decoder.decode());
      if ((size += value.byteLength) > limit) break;
      text += decoder.decode(value, {stream:true});
    }
    return null;
  } finally { stream.cancel().catch(()=>{}); }
}

// Discovery can save a large finalized read but never constitutes evidence.
export async function lpProofHints(program,fetcher=fetch) {
  try {
    if(!validAddress(program)||program===SYSTEM)return [];
    const origin=globalThis.location?.origin, api=sites.includes(origin)?origin:release.api;
    const info=await get(fetcher,api+"/api/programs/"+program+"?cluster=mainnet-beta",AbortSignal.timeout(2800));
    const row=info?.program;
    if(info?.cluster!==release.cluster||row?.cluster!==release.cluster||row.address!==program||
      !Array.isArray(row.free_proofs))return [];
    return row.free_proofs.slice(0,256).filter(p=>p?.state==="accepted"&&p.program===program&&hash(p.build_hash)&&
      hash(p.statement_hash)&&p.env_hash===release.envHash&&envelope(p.verdict));
  }catch{return [];}
}

async function match({fetcher = fetch, read, program, statementHash, buildHash, api}, signal) {
  const origin = globalThis.location?.origin;
  api ??= sites.includes(origin) ? origin : release.api;
  if ((!sites.includes(api) && api !== release.api) || !validAddress(program) || program === SYSTEM ||
      !hash(statementHash) || !hash(buildHash) || release.cluster !== "mainnet-beta") return null;

  const info = await get(fetcher, api+"/api/programs/"+program+"?cluster=mainnet-beta", signal);
  const row = info?.program;
  if (info?.cluster !== release.cluster || row?.cluster !== release.cluster || row.address !== program ||
      !Array.isArray(row.free_proofs)) return null;
  const candidates = row.free_proofs.slice(0,256).filter(p => p?.state === "accepted" &&
    p.program === program && p.statement_hash === statementHash && p.build_hash === buildHash &&
    p.env_hash === release.envHash && hash(p.id) && envelope(p.verdict)).slice(0,4);
  if (!candidates.length || signal.aborted) return null;

  const [status, chain] = await Promise.all([
    get(fetcher, api+"/api/statements/"+statementHash, signal),
    proofAccounts(release, keys => read.finalized ? read.finalized(keys) : read(keys))
  ]);
  if (signal.aborted || !envelope(status?.preflight)) return null;
  for (const p of candidates) {
    try {
      // receipt checks both Ed25519 records against the enrolled checker, the
      // market, environment, content hashes, program and proof identity.
      const {record, preflight} = receipt(release, p, chain, p.id, status);
      if (record.result !== "accepted" || preflight.v !== 1 || preflight.chain_match !== "match" ||
          !hash(preflight.x_s_sha256) || preflight.flags.length!==1 || preflight.flags[0]!=="NO_SANITY" ||
          !accepted(record.tools) || !accepted(preflight.tools) ||
          preflight.tools.lint!=="accept" || preflight.tools.build!=="ok") continue;
      return {id:p.id, statementHash, buildHash, preflightHash:record.preflight_hash, archiveHash:record.archive_sha256};
    } catch { /* A malformed listing cannot vouch for this or another proof. */ }
  }
  return null;
}

export async function matchLpReceipt(options) {
  const controller = new AbortController();
  let timer;
  try {
    const deadline = new Promise(resolve => { timer = setTimeout(() => resolve(null), 5500); });
    return await Promise.race([match(options, controller.signal), deadline]);
  } catch { return null; }
  finally { clearTimeout(timer); controller.abort(); }
}
