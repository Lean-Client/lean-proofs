// Bug bounty rounds run by outside teams ("take it" rounds such as Toly's percolator round 17): the round format, its
// checks and its balance readers. Shared by the backend (server/rounds.mjs: registration and the stored checks) and
// the page (outsideBounty.js: the same checks again, in the browser). A listing means "Lean Client checked these facts
// at slot N", nothing more: the programs exist, are executable, have no upgrade authority and their bytes hash to the
// certified SHA-256; the prize accounts exist and their balances read.
import * as M from "./market.js";

export const LOADER = "BPFLoaderUpgradeab1e11111111111111111111111";
export const LIMITS = { programs: 8, prizes: 24, links: 4, bytes: 12000 };
export const KINDS = ["token_account", "lamports", "u64_field", "percolator_portfolio", "percolator_pool"];
const KNOWN_MINTS = { EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v: "USDC", Es9vMFrzaCERmJfrF4H2FYD4KCoNkY11McCe8BenwNYB: "USDT",
  So11111111111111111111111111111111111111112: "wSOL", B2HU7PEkoKmhkMhfZa5tFN3YJdwLeLq6Fg85saoo111: "$LEAN" };
const TOKEN_PROGRAMS = [M.TOKEN, M.TOKEN_2022];
// A round states facts that are read from the chain. Its texts may not add claims of their own.
const CLAIMS = /\b(audit(ed|s|or)?|risk[\s-]*free|guarante+(d|es?)?|safe(ty|st|r|ly)?|trustless|secure[d]?|verified|official|certified|insured|endorsed|approved)\b/i;
export const ID = /^(?=.{5,48}$)[a-z0-9]+(?:-[a-z0-9]+)+$/;

const short = (a) => `${a.slice(0, 4)}…${a.slice(-4)}`;
const u64 = (d, o) => new DataView(d.buffer, d.byteOffset, d.byteLength).getBigUint64(o, true);
const tag = (d) => String.fromCharCode(...d.slice(0, 4));
const key = (d, o) => M.b58encode(d.slice(o, o + 32));
export const unitOf = (mint) => KNOWN_MINTS[mint] || short(mint);

// ---------------------------------------------------------------- the format

/** A registrant's round → the normalised round (fixed key order, so that its JSON is canonical), or throws an Error
 * whose `reasons` lists every problem in plain words. */
export function parseRound(x) {
  const why = [], need = (ok, msg) => { if (!ok) why.push(msg); return ok; };
  if (!x || typeof x !== "object" || Array.isArray(x)) throw Object.assign(new Error("a round is a JSON object"), { reasons: ["a round is a JSON object"] });
  if (JSON.stringify(x).length > LIMITS.bytes) throw Object.assign(new Error("too large"), { reasons: [`a round is at most ${LIMITS.bytes} bytes of JSON`] });
  const known = ["version", "id", "name", "team", "summary", "rules_url", "cluster", "programs", "prizes", "start", "end", "links"];
  for (const k of Object.keys(x)) need(known.includes(k), `unknown field: ${String(k).slice(0, 40)}`);
  const ascii = (v, max, what, opt = false) => {
    if (v == null && opt) return null;
    if (!need(typeof v === "string" && /^[\x20-\x7e]+$/.test(v) && v.trim() && v.length <= max, `${what}: plain ASCII text, 1 to ${max} characters`)) return null;
    need(!CLAIMS.test(v), `${what}: words such as audited, safe, guaranteed, verified or official are not taken (the page shows what was checked)`);
    need(!/[<>]|:\/\//.test(v), `${what}: no links or markup`);
    return v.trim().replace(/\s+/g, " ");
  };
  const link = (v, what) => {
    let u; try { u = new URL(v); } catch {}
    return need(typeof v === "string" && v.length <= 200 && u?.protocol === "https:" && !u.username && !u.password && !u.port && u.hostname.includes("."), `${what}: an https link of at most 200 characters`) ? u.href : null;
  };
  const time = (v, what, opt = false) => {
    if (v == null && opt) return null;
    const t = typeof v === "string" && /^\d{4}-\d\d-\d\dT\d\d:\d\d(:\d\d)?(\.\d+)?Z$/.test(v) ? Date.parse(v) : NaN;
    return need(t > Date.UTC(2020, 0) && t < Date.UTC(2100, 0), `${what}: a UTC time such as 2026-12-25T04:59:00Z`) ? new Date(t).toISOString().replace(".000Z", "Z") : null;
  };
  const list = (v, max, what) => (need(Array.isArray(v) && v.length >= (what === "links" ? 0 : 1) && v.length <= max, `${what}: a list of ${what === "links" ? 0 : 1} to ${max}`) ? v : []);
  need(x.version == null || x.version === 1, "version: 1");
  need(typeof x.id === "string" && ID.test(x.id), "id: 5 to 48 lowercase letters and digits in words joined by hyphens, such as percolator-r17 (it is the page's address)");
  need(x.cluster === "mainnet-beta" || x.cluster === "mainnet", "cluster: mainnet-beta");
  const programs = list(x.programs, LIMITS.programs, "programs").map((p, i) => ({
    name: ascii(p?.name, 48, `programs[${i}].name`),
    address: need(M.isKey(p?.address), `programs[${i}].address: a base58 address`) ? p.address : null,
    certified_sha256: need(typeof p?.certified_sha256 === "string" && /^[0-9a-f]{64}$/.test(p.certified_sha256), `programs[${i}].certified_sha256: 64 lowercase hex digits`) ? p.certified_sha256 : null,
  }));
  const owners = new Set(programs.map((p) => p.address).filter(Boolean));
  const prizes = list(x.prizes, LIMITS.prizes, "prizes").map((p, i) => {
    const at = `prizes[${i}]`, kind = need(KINDS.includes(p?.kind), `${at}.kind: one of ${KINDS.join(", ")}`) ? p.kind : null;
    const out = { label: ascii(p?.label, 48, `${at}.label`), address: need(M.isKey(p?.address), `${at}.address: a base58 address`) ? p.address : null, kind };
    const allowed = ["label", "address", "kind", ...(kind === "u64_field" ? ["owner", "offset", "decimals", "unit", "tag", "size"] : [])];
    for (const k of Object.keys(p || {})) need(allowed.includes(k), `${at}: ${String(k).slice(0, 40)} is not a field of ${kind || "this kind"}`);
    if (kind === "u64_field") {
      out.owner = need(owners.has(p.owner), `${at}.owner: one of the round's programs (the program that owns the account)`) ? p.owner : null;
      const size = p.size == null ? null : need(Number.isInteger(p.size) && p.size >= 8 && p.size <= 10485760, `${at}.size: the account's data length in bytes`) ? p.size : null;
      out.offset = need(Number.isInteger(p.offset) && p.offset >= 0 && p.offset + 8 <= (size ?? 10485760), `${at}.offset: where the little-endian u64 balance starts`) ? p.offset : null;
      out.decimals = need(Number.isInteger(p.decimals) && p.decimals >= 0 && p.decimals <= 18, `${at}.decimals: 0 to 18`) ? p.decimals : null;
      out.unit = need(typeof p.unit === "string" && /^[A-Za-z0-9$._-]{1,10}$/.test(p.unit), `${at}.unit: 1 to 10 letters, such as USDC`) ? p.unit : null;
      out.tag = p.tag == null ? null : need(typeof p.tag === "string" && /^[\x21-\x7e]{1,8}$/.test(p.tag), `${at}.tag: the 1 to 8 ASCII letters the account starts with`) ? p.tag : null;
      out.size = size;
    }
    return out;
  });
  for (const [what, xs] of [["programs", programs], ["prizes", prizes]]) need(new Set(xs.map((p) => p.address)).size === xs.length, `${what}: each address once`);
  const links = list(x.links ?? [], LIMITS.links, "links").map((l, i) => ({ label: ascii(l?.label, 32, `links[${i}].label`), url: link(l?.url, `links[${i}].url`) }));
  const round = { version: 1, id: x.id, name: ascii(x.name, 80, "name"), team: ascii(x.team, 48, "team", true), summary: ascii(x.summary, 280, "summary", true),
    rules_url: link(x.rules_url, "rules_url"), cluster: "mainnet-beta", programs, prizes, start: time(x.start, "start"), end: time(x.end, "end", true), links };
  if (round.start && round.end) need(round.end > round.start, "end: after start");
  if (why.length) throw Object.assign(new Error(why[0]), { reasons: why.slice(0, 20) });
  return round;
}

/** Toly's percolator-cli round file (mainnet-<round>.json) and its CERTIFIED file (sha256 and file name a line) → a
 * round, with the rest (id, name, rules_url, start, ...) from `meta`. Prizes: the traders' and the market maker's
 * portfolios and each market's insurance and buffer pools; the keeper's portfolios are working money, not prizes. */
export function fromPercolator(cfg, certified, meta = {}) {
  const files = { "percolator.so": ["core", "Core (the DEX)"], "insurance_module.so": ["insurance", "Insurance pools"], "reward_module.so": ["reward", "Reward auctions"],
    "oracle_adapter.so": ["oracleAdapter", "Oracle adapter"], "propamm.so": ["propAmm", "PropAMM (market maker)"] };
  const sums = Object.fromEntries(String(certified || "").split("\n").map((l) => l.trim().split(/\s+/)).filter((l) => l.length === 2 && files[l[1]]).map(([h, f]) => [files[f][0], h]));
  const order = ["core", "insurance", "reward", "oracleAdapter", "propAmm"];
  const name = Object.fromEntries(Object.values(files));
  const plural = (n) => `${n} market${n === 1 ? "" : "s"}`;
  return {
    ...meta, cluster: cfg?.cluster,
    programs: order.filter((k) => cfg?.[k]).map((k) => ({ name: name[k], address: cfg[k], certified_sha256: sums[k] })),
    prizes: [
      ...(cfg?.traders || []).map((t) => ({ label: `A trader with ${plural(Object.keys(t.positions || {}).length)}`, address: t.portfolio, kind: "percolator_portfolio" })),
      ...(cfg?.maker ? [{ label: "The market maker", address: cfg.maker, kind: "percolator_portfolio" }] : []),
      ...(cfg?.markets || []).flatMap((m) => [{ label: `${m.symbol} insurance pool`, address: m.insurancePool, kind: "percolator_pool" }, { label: `${m.symbol} buffer pool`, address: m.bufferPool, kind: "percolator_pool" }]),
    ],
  };
}

export const canonical = (round) => JSON.stringify(round);
export const roundHash = (round) => M.hex(M.sha256(new TextEncoder().encode(canonical(round))));
/** The text a registrant's wallet signs (signMessage, UTF-8) to list a round. */
export const signText = (round, registrant) =>
  `Lean Client: list this bug bounty round\nid: ${round.id}\nround sha256: ${roundHash(round)}\nregistrant: ${registrant}\nLean Client checks the programs and prize accounts and publishes what it read.`;

// ---------------------------------------------------------------- the checks

/** Check one ELF after the 45-byte loader header. Bytes past the section table
 * must all be zero before either hash is eligible. sha256 keeps the ELF's own
 * trailing zeros. solana-verify removes them too (get_binary_hash). */
export function programCode(d) {
  if (!d || d.length < 45 + 64 || new DataView(d.buffer, d.byteOffset).getUint32(0, true) !== 3) return { problem: "not a program-data account" };
  const elf = d.subarray(45), v = new DataView(elf.buffer, elf.byteOffset, elf.byteLength);
  const end = Number(v.getBigUint64(0x28, true)) + v.getUint16(0x3a, true) * v.getUint16(0x3c, true);
  const authority = d[12] ? key(d, 13) : null, slot = u64(d, 4);
  if (tag(elf) !== "\x7fELF" || end > elf.length || !elf.subarray(end).every((x) => x === 0)) return { authority, slot, problem: "the bytes are not one ELF followed by zeros" };
  let trimmed = end;
  while (trimmed > 0 && elf[trimmed - 1] === 0) trimmed--;
  const sha256 = M.hex(M.sha256(elf.subarray(0, end)));
  const sha256SolanaVerify = trimmed === end ? sha256 : M.hex(M.sha256(elf.subarray(0, trimmed)));
  return { authority, slot, size: end, sha256, sha256SolanaVerify };
}

/** Each program read and checked: { name, address, sha256 (certified), programData, authority, frozen, slot, size,
 * sha256Live (full ELF), sha256SolanaVerify, hashConvention, match, problem }.
 * Keep both the original signed digest and the existing full ELF field stable. */
export async function checkPrograms(read, programs) {
  const accts = await read(programs.map((p) => p.address));
  const pds = accts.map((a) => (a?.owner === LOADER && a.executable && a.data.length >= 36 && new DataView(a.data.buffer, a.data.byteOffset).getUint32(0, true) === 2 ? key(a.data, 4) : null));
  const byPd = new Map();
  for (const pd of pds.filter(Boolean)) byPd.set(pd, (await read([pd]))[0]); // one at a time: program data can be megabytes
  return programs.map((p, i) => {
    const base = { name: p.name, address: p.address, sha256: p.certified_sha256 ?? p.sha256 }, pd = pds[i], acc = pd && byPd.get(pd);
    if (!accts[i]) return { ...base, problem: "no account at this address" };
    if (!pd || acc?.owner !== LOADER) return { ...base, problem: accts[i].executable ? "not a program of the upgradeable loader" : "not an executable program" };
    const c = programCode(acc.data);
    const hashConvention = c.problem ? null : base.sha256 === c.sha256 ? "elf"
      : base.sha256 === c.sha256SolanaVerify ? "solana-verify" : null;
    return { ...base, programData: pd, authority: c.authority, frozen: c.authority === null, slot: c.slot == null ? null : Number(c.slot), size: c.size ?? null,
      sha256Live: c.sha256 ?? null, sha256SolanaVerify: c.sha256SolanaVerify ?? null, hashConvention,
      match: hashConvention !== null, problem: c.problem ?? null };
  });
}

/** Each prize account read: { label, address, kind, amount (bigint) | null, decimals, unit, mint, note, problem }, plus
 * for a percolator pool its `shares` and `pool` (insurance | buffer); and `totals`, by token. Two rounds of reads. */
export async function readPrizes(read, round) {
  const owners = new Set(round.programs.map((p) => p.address)), ps = round.prizes;
  const first = await read(ps.map((p) => p.address));
  const next = new Set(), mine = (a) => a && owners.has(a.owner);
  ps.forEach((p, i) => {
    const d = first[i]?.data;
    if (!d) return;
    if (p.kind === "token_account" && TOKEN_PROGRAMS.includes(first[i].owner) && d.length >= 165) next.add(key(d, 0));
    if (p.kind === "percolator_pool" && mine(first[i]) && d.length === 168 && tag(d) === "INSP") { next.add(key(d, 88)); next.add(key(d, 120)); }
    if (p.kind === "percolator_portfolio" && mine(first[i]) && d.length === 904 && tag(d) === "PFLO") next.add(key(d, 8));
  });
  const more = [...next], got = more.length ? await read(more) : [], second = new Map(more.map((k, i) => [k, got[i]]));
  const decimalsOf = (mint) => { const m = second.get(mint); return m && TOKEN_PROGRAMS.includes(m.owner) && m.data.length >= 82 ? m.data[44] : null; };
  const prizes = ps.map((p, i) => {
    const a = first[i], d = a?.data, out = { label: p.label, address: p.address, kind: p.kind, amount: null, decimals: null, unit: null, mint: null, note: null, problem: null };
    const fail = (problem) => ({ ...out, problem });
    if (!a) return fail("no account at this address");
    if (p.kind === "lamports") return { ...out, amount: a.lamports, decimals: 9, unit: "SOL" };
    if (p.kind === "token_account") {
      if (!TOKEN_PROGRAMS.includes(a.owner) || d.length < 165) return fail("not a token account");
      const mint = key(d, 0), decimals = decimalsOf(mint);
      return decimals == null ? fail("its mint could not be read") : { ...out, amount: u64(d, 64), decimals, unit: unitOf(mint), mint };
    }
    if (p.kind === "u64_field") {
      if (a.owner !== p.owner) return fail(`not owned by the program ${short(p.owner)}`);
      if (p.size != null && d.length !== p.size) return fail(`the account has ${d.length} bytes, not ${p.size}`);
      if (p.tag && String.fromCharCode(...d.slice(0, p.tag.length)) !== p.tag) return fail(`the account does not start with ${p.tag}`);
      if (d.length < p.offset + 8) return fail("the account is shorter than the balance field");
      return { ...out, amount: u64(d, p.offset), decimals: p.decimals, unit: p.unit, note: "unit as stated by the round" };
    }
    if (!mine(a)) return fail("not owned by one of the round's programs");
    if (p.kind === "percolator_portfolio") {
      if (d.length !== 904 || tag(d) !== "PFLO") return fail("not a percolator portfolio (PFLO, 904 bytes)");
      const dex = second.get(key(d, 8)), legs = Array.from({ length: 8 }, (_, j) => d[136 + j * 96]).filter(Boolean).length;
      if (!mine(dex) || dex.data.length < 80 || tag(dex.data) !== "PDEX") return fail("its exchange account could not be read");
      const mint = key(dex.data, 8);
      return { ...out, amount: u64(d, 104), decimals: dex.data[5], unit: unitOf(mint), mint, legs,
        note: `cash in the portfolio; ${legs} open position${legs === 1 ? "" : "s"}, whose gains and losses are not counted here` };
    }
    if (d.length !== 168 || tag(d) !== "INSP") return fail("not a percolator pool (INSP, 168 bytes)");
    const market = second.get(key(d, 88)), mint = key(d, 120), decimals = decimalsOf(mint), which = d[5] === 0 ? "insurance" : d[5] === 1 ? "buffer" : null;
    if (!which) return fail("an unknown kind of pool");
    if (!mine(market) || market.data.length !== 456 || tag(market.data) !== "MKTP") return fail("its market could not be read");
    if (decimals == null) return fail("its mint could not be read");
    const fronted = which === "insurance" ? u64(market.data, 384) : 0n, shares = u64(d, 16);
    return { ...out, amount: u64(market.data, which === "insurance" ? 368 : 392), decimals, unit: unitOf(mint), mint, pool: which, shares, market: key(d, 88),
      note: `kept in its market's account ${short(key(d, 88))}${fronted ? `; ${fmtAmount(fronted, decimals)} lent to winners now` : ""}` };
  });
  return { prizes, totals: totalsOf(prizes) };
}
export function totalsOf(prizes) {
  const by = new Map();
  for (const p of prizes) if (p.amount != null) {
    const k = p.mint || p.unit, t = by.get(k) || { unit: p.unit, mint: p.mint, decimals: p.decimals, amount: 0n };
    if (t.decimals === p.decimals) t.amount += p.amount;
    by.set(k, t);
  }
  return [...by.values()];
}
export function fmtAmount(v, decimals) {
  const s = BigInt(v).toString().padStart(decimals + 1, "0"), whole = s.slice(0, s.length - decimals), frac = decimals ? s.slice(-decimals).slice(0, 2).padEnd(2, "0") : "";
  return Number(whole).toLocaleString("en-US") + (decimals ? "." + frac : "");
}

/** Plain reasons why a round may not be listed (empty: it may). */
export function refusals(programs, prizes) {
  const why = [];
  for (const p of programs) {
    const who = `program ${p.name} (${p.address})`;
    if (p.problem && !p.sha256Live) why.push(`${who}: ${p.problem}`);
    else {
      if (!p.frozen) why.push(`${who}: upgradeable, its upgrade authority is ${p.authority}; only programs nobody can change are listed`);
      if (!p.match) why.push(`${who}: certified SHA-256 ${p.sha256} differs from both deployed hashes (ELF ${p.sha256Live}, solana-verify ${p.sha256SolanaVerify})`);
    }
  }
  for (const p of prizes) if (p.problem) why.push(`prize ${p.label} (${p.address}): ${p.problem}`);
  return why;
}
