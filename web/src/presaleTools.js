// Read-only tools for presale discovery and planning. The transaction path always
// reads its mint, wallet, receipt, program and current terms independently.
import { PUMP } from "./pump.js";
import { contribution, shares } from "./launch.js";
import { quoteNet } from "./raiseToken.js";
import { netAmount } from "./creatorToken.js";
import { isKey } from "./market.js";

const max = (a, b) => a > b ? a : b;
const min = (a, b) => a < b ? a : b;
const U64 = (1n << 64n) - 1n;
const validAddress = key => typeof key === "string" && key.length <= 44 && isKey(key);

/** Match the wallet's existing receipts one by one. The UI tops up the first.
 * Every receipt rounds separately, including its refund of excess demand. */
export function personalOutcomes(l, receipts, request) {
  const amounts = receipts.map(({ r }) => r.amount);
  const previous = amounts.reduce((a, b) => a + b, 0n);
  if(request<0n||request>U64)return {error:3};
  const net=quoteNet(l,request);
  const tx = request === 0n && previous ? { accepted: 0n, remainingAfter: l.walletCap ? max(0n, l.walletCap - previous) : null }
    : contribution(l.raw ?? l, net, previous);
  if(l.extendedQuote && !tx.error && tx.accepted!==net)return {error:21};
  if (tx.error) return tx;
  const total = previous + tx.accepted, raised = l.raised + tx.accepted;
  amounts[0] = (amounts[0] ?? 0n) + tx.accepted;
  const failureRefund = amounts.reduce((sum,a)=>sum+quoteNet(l,a),0n);
  // The range starts after the proposed credit. Later contributions cannot
  // change how much the wallet was allowed to contribute at this point.
  const strict = l.terms.fill === 1;
  const upper = strict ? l.hard : min(U64, max(raised, l.hard) * 2n);
  const atDemand = demand => {
    if (typeof demand !== "bigint" || demand < raised || demand > (strict ? l.hard : U64)) return null;
    if (demand < l.soft) return { demand, tokens:0n, used:0n, back:failureRefund,
      refundFee:total-failureRefund, tokenFee:0n, failed:true };
    let tokens = 0n, back = 0n, used = 0n, tokenFee = 0n;
    // Let the venue quote each scenario, including any SOL left by rounding.
    for (const amount of amounts) {
      const part = shares({ ...l, raised:demand }, amount);
      const received = netAmount(part.tokens,l.transferFee,l.epoch);
      tokens += received;
      tokenFee += part.tokens - received;
      back += quoteNet(l,part.back);
      used += part.used;
    }
    return { demand, tokens, back, used, tokenFee, refundFee:total-used-back };
  };
  const row = (label,demand) => demand < raised ? {label,demand,passed:true} : {label,...atDemand(demand)};
  const rows = [row("Soft cap", l.soft), row("With you", raised), row("Hard cap", l.hard)];
  const more = min(U64, l.hard * 5n / 4n);
  if (!l.terms.fill && more > max(raised, l.hard)) rows.push(row("25% over", more));
  if (more !== l.hard * 5n / 4n && rows.length === 4) rows[3].label = "Over cap";
  return { ...tx, rows, previous, total, raised, upper, atDemand, failureRefund, retained: net - tx.accepted, ...(l.extendedQuote?{transferFee:request-net}:{}) };
}

// Compare only the recorded on-chain token labels. Project descriptions,
// pictures and symbols are never authority for the mint or launch signer.
const label = (s, symbol) => String(s || "").normalize("NFKC").toLowerCase()
  .replace(/[\p{Cf}\p{Cc}\s]+/gu, "").replace(symbol ? /^\$+/ : /^$/, "");
export function mintIndex(items) {
  const index = new Map();
  for (const r of items) {
    for (const key of ["name", "symbol"]) {
      const id = label(r.name?.[key], key === "symbol");
      if (!id) continue;
      const k = key + "/" + id;
      if (!index.has(k)) index.set(k, new Map());
      index.get(k).set(String(r.l.mint), r);
    }
  }
  return index;
}
export function similarMints(index, r) {
  const matches = new Map(), labels = [];
  for (const key of ["symbol", "name"]) {
    const id = label(r.name?.[key], key === "symbol");
    let hit = false;
    for (const [mint, other] of index?.get(key + "/" + id) || []) {
      if (mint === String(r.l.mint) || other.address === r.address) continue;
      matches.set(mint, other);
      hit = true;
    }
    if (hit) labels.push(key === "symbol" ? "ticker" : "name");
  }
  return { labels, others: [...matches.values()] };
}

const watchKey = c => "launch.follow.v1." + c;
export function follows(cluster) {
  try {
    const rows = JSON.parse(localStorage.getItem(watchKey(cluster)) || "[]");
    if (Array.isArray(rows)) return new Set(rows.slice(0, 100).filter(validAddress));
  } catch {}
  return new Set();
}
export function toggleFollow(cluster, address) {
  if (!validAddress(address)) throw Error("Invalid Fair Launch address.");
  const saved = follows(cluster);
  if (saved.has(address)) saved.delete(address);
  else {
    if (saved.size >= 100) throw Error("Unfollow one Fair Launch to save another.");
    saved.add(address);
  }
  try { localStorage.setItem(watchKey(cluster), JSON.stringify([...saved])); }
  catch { throw Error("Allow local storage to follow Fair Launches on this device."); }
  return saved.has(address);
}

const stamp = t => new Date(t * 1000).toISOString().replace(/[-:]/g, "").slice(0, 15) + "Z";
const text = value => String(value).replace(/[\p{Cc}\p{Cf}]/gu, " ").replace(/[\\,;]/g, "\\$&");
// RFC 5545 folds at 75 octets, without splitting a UTF-8 code point.
function fold(line) {
  let out = "", width = 0;
  const encode = new TextEncoder();
  for (const ch of line) {
    const n = encode.encode(ch).length;
    if (width + n > 75) { out += "\r\n "; width = 1; }
    out += ch;
    width += n;
  }
  return out;
}
export function openingEvent(r, cluster, now, client=false) {
  const start = r.l.start, mint = String(r.l.mint);
  if (!validAddress(r.address) || !validAddress(mint) || !["mainnet-beta", "devnet"].includes(cluster) ||
      !Number.isSafeInteger(start) || start <= now || start >= 253402300000) throw Error("Opening reminder unavailable.");
  const title = (cluster === "devnet" ? "Devnet · " : "") + text(r.name?.name || r.name?.symbol || mint.slice(0, 8)) + " Fair Launch opens";
  const url = (client ? "https://leanclient.app/presales/" : "https://launch.leanclient.app/") + r.address + "/" + cluster;
  return ["BEGIN:VCALENDAR", "VERSION:2.0", "PRODID:-//Lean Client//Lean Launch//EN", "BEGIN:VEVENT",
    "UID:" + r.address + "." + cluster + "@launch.leanclient.app", "DTSTAMP:" + stamp(now),
    "DTSTART:" + stamp(start), "DTEND:" + stamp(start + 900), "TRANSP:TRANSPARENT", "SUMMARY:" + title,
    "URL:" + url, "DESCRIPTION:Check the Fair Launch before contributing.\\nMint " + mint + "\\n" + url,
    "BEGIN:VALARM", "ACTION:DISPLAY", start - now > 600 ? "TRIGGER:-PT10M" : "TRIGGER:PT0S",
    "DESCRIPTION:" + title, "END:VALARM", "END:VEVENT", "END:VCALENDAR", ""].map(fold).join("\r\n");
}

// An explicit, local save. Only editable public fields are serializable.
// No wallet approvals, files from the device, cached checks, signers or transactions.
const strings = (obj, fields) => Object.fromEntries(Object.entries(fields).map(([key, length]) => {
  const value = obj?.[key];
  if (typeof value !== "string" || value.length > length || /\0/.test(value)) throw Error("Invalid " + key);
  return [key, value];
}));
const pick = (v, allowed) => {
  if (!allowed.includes(v)) throw Error("Invalid selection.");
  return v;
};
const bool = value => pick(value, [false, true]);
const project = p => {
  const out = strings(p, { description: 500, website: 200, twitter: 200, telegram: 200, image: 1500000 });
  if (out.image && !/^data:image\/(png|webp|jpeg|gif);base64,[a-z0-9+/]+={0,2}$/i.test(out.image)) throw Error("Invalid artwork.");
  return out;
};
const nativeFees = f => ({
  ...strings(f, { rate:32, compound:32, periods:32, frequency:32, linear:32, exponential:32,
    activationDelay:32, filter:32, decay:32, retained:32, maxVolatility:32, control:32,
    virtualA:32, virtualB:32 }),
  mode:pick(f.mode, [0,1,2]), schedule:pick(f.schedule, [0,1,2]), byTime:bool(f.byTime),
  adjustable:bool(f.adjustable), dynamic:bool(f.dynamic),
});
const tokenOptions = f => ({
  ...strings(f,{freezeAuthority:44,permanentDelegate:44,transferHook:44,transferHookAuthority:44,
    rate:22,maximum:22,authority:44,withdrawAuthority:44}),
  freeze:bool(f.freeze), delegate:bool(f.delegate), tax:bool(f.tax), hook:bool(f.hook),
});
function fields(w, cluster) {
  const native = w.venue === 4 || w.venue === 5 || w.venue === PUMP;
  if (native && cluster !== "mainnet-beta") throw Error("Invalid network for this venue.");
  const tm = { ...strings(w.tm, { name: 128, symbol: 64, uri: 512, decimals: 8, supply: 48 }),
    lock: bool(w.tm.lock), mode: pick(w.tm.mode, ["new", "old"]), program: pick(w.tm.program, ["spl", "2022"]) };
  // A confirmed token must be looked up as an existing mint on resume.
  if (tm.mode === "new" && w.tm.made) {
    if (!validAddress(w.mint) || w.mint !== w.tm.made) throw Error("Invalid mint.");
    tm.mode = "old";
  }
  if (w.venue===PUMP && (w.mint || tm.mode!=="new" || w.quote!==0 || w.customQuote || w.handover ||
      w.mintMode!==0 || w.customToken || w.contributorPct!=null || w.teamPct!=="0" || w.lp!=null || w.nativeFees!=null))
    throw Error("Incompatible Pump.fun draft.");
  if (w.tier !== null && !validAddress(w.tier)) throw Error("Invalid fee tier.");
  const customQuote=w.customQuote===true;
  if(customQuote && (cluster!=="mainnet-beta" || w.quote!==1 || !validAddress(w.quoteMint)))throw Error("Invalid raise token.");
  const data = strings(w, { mint: 64, soft: 257, hard: 257, walletCap: 257, team: 64, teamPct: 40,
    protoPct: 40, bps: 40, pp: 64, phash: 128, seed: 128, lpOther: 64, dfee: 40, aStart: 40, aMin: 40 });
  return { ...data, ...(customQuote?{customQuote,quoteMint:w.quoteMint}:{}), tm, ...(w.contributorPct == null ? {} : strings(w,{contributorPct:6})), capMode:pick(w.capMode ?? (w.walletCap ? "fixed" : "off"),["auto","dynamic","fixed","off"]),
    ...(w.walletCapPct == null ? {} : strings(w,{walletCapPct:6})), ...(w.nativeFees == null ? {} : {nativeFees:nativeFees(w.nativeFees)}), quote: pick(w.quote, [0, 1]), fill: pick(w.fill, [0, 1]),
    ...(w.venue === 5 ? {dlmmStep:pick(w.dlmmStep ?? 100,[25,50,100,200]),
      ...strings({dlmmFee:w.dlmmFee ?? "1"},{dlmmFee:40})} : {}),
    venue: pick(w.venue, [1, 2, 3, 4, 5, PUMP]), lp: pick(w.lp, native ? [null, 0, 1] : [null, 0, 1, 2]), lpTo: pick(w.lpTo, ["me", "other", "proto"]),
    tier: w.tier, anti: bool(w.anti), dyn: bool(w.dyn), qOnly: bool(w.qOnly), handover: bool(w.handover),
    ...(w.tokenOptions == null ? {} : {tokenOptions:tokenOptions(w.tokenOptions)}),
    ...(w.customToken == null ? {} : {customToken:bool(w.customToken)}),
    mintMode: pick(w.mintMode, [0, 1, 2]), newProject: project(w.newProject), saleProject: project(w.saleProject) };
}

export const draftKey = (cluster, wallet) => "launch.wizard.v1." + cluster + "." + (wallet || "guest");
export function saveDraft(w, wallet, now) {
  const time = value => value ? Date.parse(value) / 1000 : null;
  const immediate = w.immediate === true;
  if (immediate && w.cluster !== "mainnet-beta") throw Error("Unsupported opening mode.");
  const record = { version: w.customQuote ? 4 : immediate ? 3 : w.contributorPct == null ? 1 : 2, cluster: w.cluster, wallet, updated: now,
    ...(immediate ? {start:null,end:null,...strings(w,{instantHours:10})} : {start:time(w.start),end:time(w.end)}),
    form: fields(w, w.cluster) };
  localStorage.setItem(draftKey(w.cluster, wallet), JSON.stringify(record));
  return record;
}
export function loadDraft(cluster, wallet, localInput) {
  const raw = localStorage.getItem(draftKey(cluster, wallet));
  if (!raw) return null;
  if (raw.length > 3100000) throw Error("Oversized draft.");
  const d = JSON.parse(raw);
  const customQuote=d?.version===4;
  if(customQuote !== (d?.form?.customQuote===true)) throw Error("Invalid quote draft.");
  const immediate = d?.version === 3 || (customQuote && d.instantHours!=null);
  if (immediate && (cluster !== "mainnet-beta" || d.start !== null || d.end !== null || typeof d.instantHours !== "string"))
    throw Error("Invalid instant draft.");
  if (![1,2,3,4].includes(d?.version) || (!immediate && !customQuote && ((d.version === 2) !== (d.form?.contributorPct != null) || d.instantHours != null)) || d.cluster !== cluster || d.wallet !== wallet ||
      !Number.isSafeInteger(d.updated) || d.updated <= 0 || d.updated > 4102444800) throw Error("Invalid draft.");
  const form = fields(d.form, cluster);
  if (form.capMode === "dynamic" && form.walletCapPct == null) throw Error("Missing wallet limit.");
  // Restoring a draft never authorizes an announcement. The planner checks
  // the current cluster and quote again even if saved settings were edited.
  const local = value => {
    if (value === null) return "";
    if (!Number.isSafeInteger(value) || value < 0 || value > 4102444800) throw Error("Invalid time.");
    const out = localInput(value);
    if (Date.parse(out) !== value * 1000) throw Error("Ambiguous local time.");
    return out;
  };
  if (immediate) Object.assign(form,{immediate:true,...strings(d,{instantHours:10})});
  form.start = local(d.start);
  form.end = local(d.end);
  form.openPick = form.lenPick = null;
  form.len = d.start && d.end && d.end > d.start ? d.end - d.start : 3 * 86400;
  return { form, updated: d.updated };
}
