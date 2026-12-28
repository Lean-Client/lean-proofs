import { isKey } from "./market.js";

const digest = value => typeof value === "string" && /^[0-9a-f]{64}$/.test(value);
const limit = 16 * 1024;

// The registry's /status/{program} response normally omits the address. Bind
// the request to the program on a fixed origin and never follow redirects.
async function readStatus(url, signal) {
  const response = await fetch(url, {
    signal, credentials:"omit", referrerPolicy:"no-referrer", cache:"no-store", redirect:"error"
  });
  if (response.status !== 200 || response.redirected || (response.url && response.url !== url) ||
      !/^application\/json(?:;|$)/i.test(response.headers.get("content-type") || "") ||
      +response.headers.get("content-length") > limit) {
    response.body?.cancel().catch(() => {});
    return null;
  }
  const reader = response.body.getReader(), decoder = new TextDecoder("utf-8", {fatal:true});
  let size = 0, text = "";
  try {
    for (;;) {
      const {done, value} = await reader.read();
      if (done) return JSON.parse(text + decoder.decode());
      if ((size += value.byteLength) > limit) return null;
      text += decoder.decode(value, {stream:true});
    }
  } finally { reader.cancel().catch(() => {}); }
}

// sha256 is computed from the current deployed bytes using solana-verify's
// trailing-zero convention. The launch pin alone cannot establish a build.
export async function protocolBuild({ program, cluster, sha256, signal }) {
  const unknown = {status:"unavailable"};
  if (cluster !== "mainnet-beta" || signal?.aborted || !digest(sha256) ||
      typeof program !== "string" || program.length > 44 || !isKey(program)) return unknown;
  try {
    const timeout = AbortSignal.timeout(6000);
    const stop = signal ? AbortSignal.any([signal, timeout]) : timeout;
    const s = await readStatus("https://verify.osec.io/status/" + program, stop);
    if (!s || stop.aborted || typeof s.is_verified !== "boolean" || s.is_closed !== false ||
        (s.program_id !== undefined && s.program_id !== program)) return unknown;
    // A stale registry snapshot is not evidence that today's build differs.
    if (s.on_chain_hash !== sha256 && s.on_chain_hash !== "") return unknown;
    if (!s.is_verified && s.executable_hash === "") return {status:"unverified"};
    if (s.on_chain_hash !== sha256 || !digest(s.executable_hash)) return unknown;
    if (!s.is_verified) return {status:s.executable_hash === sha256 ? "unverified" : "mismatch"};
    if (s.executable_hash !== sha256 || typeof s.last_verified_at !== "string" ||
        !Number.isFinite(Date.parse(s.last_verified_at)) || typeof s.repo_url !== "string" ||
        new URL(s.repo_url).protocol !== "https:") return unknown;
    return {status:"verified"};
  } catch { return unknown; }
}
