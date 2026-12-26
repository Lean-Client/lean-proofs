// Bug bounty rounds of outside teams (web/src/round.js has the format and the checks). Anyone may register a round
// with a wallet's signature; the backend checks it on mainnet (finalized) and lists it only if every program exists,
// is executable, has no upgrade authority and hashes to its certified SHA-256, and every prize account reads. Like
// the directory (programs.mjs), listing runs no code and costs nothing; nothing is signed or sent here.
//
// State (JSON lines, replayed by index.mjs): { t: "round", e }  a registration;  { t: "rcheck", id, c }  a later check
// whose outcome changed;  { t: "roundset", id, set }  the owner's hand (hidden).
//
// Impersonation: a round's team name is shown only when the registrant's wallet is linked to one of its programs on
// chain (it signed a successful Deploy, Upgrade or SetAuthority of that program's data, found in the program data's
// finalized history), or when Lean Client listed the round by hand. Only such rounds are featured. An id held by an
// unlinked registration passes to a linked registrant of the same id.
import * as M from "../web/src/market.js";
import { parseRound, fromPercolator, roundHash, signText, checkPrograms, readPrizes, refusals, LOADER } from "../web/src/round.js";

const SITE = "https://leanclient.app";
const plain = (x) => JSON.parse(JSON.stringify(x, (_, v) => (typeof v === "bigint" ? v.toString() : v)));
const refuse = (status, message, extra = {}) => Object.assign(new Error(message), { status, visitor: true, extra });
const LOADER_OPS = { 2: [1, 7, "deployed"], 3: [0, 6, "upgraded"], 4: [0, 1, "set the upgrade authority of"], 7: [0, 1, "set the upgrade authority of"] };

/** A reader of finalized accounts in the page's shape ({ owner, lamports, data, executable } or null); `read.slot`:
 * the highest slot it read at. */
export function finalizedReader(call) {
  const read = async (keys) => {
    const out = [];
    for (let i = 0; i < keys.length; i += 100) {
      const r = await call("getMultipleAccounts", [keys.slice(i, i + 100), { encoding: "base64", commitment: "finalized" }]);
      if (!Array.isArray(r?.value) || r.value.length !== Math.min(100, keys.length - i)) throw new Error("the node returned an incomplete account read");
      read.slot = Math.max(read.slot, Number(r.context?.slot) || 0);
      out.push(...r.value.map((v) => v && { owner: v.owner, lamports: BigInt(v.lamports), data: new Uint8Array(Buffer.from(v.data[0], "base64")), executable: !!v.executable }));
    }
    return out;
  };
  read.slot = 0;
  return read;
}

/** Whether `wallet` signed a successful upgradeable-loader Deploy, Upgrade or SetAuthority of one of the checked
 * programs' data: { program, signature, slot, how } or null. At most 3 programs, and of each the 4 newest and 4 oldest
 * of its last 1000 successful transactions (a frozen program's are its deploy and the burn of its key). */
export async function linkOf(call, wallet, programs) {
  for (const p of programs.filter((x) => x.programData).slice(0, 3)) {
    const sigs = (await call("getSignaturesForAddress", [p.programData, { limit: 1000, commitment: "finalized" }]) || []).filter((s) => s.err == null);
    for (const s of [...new Set([...sigs.slice(0, 4), ...sigs.slice(-4)])]) {
      const tx = await call("getTransaction", [s.signature, { encoding: "json", commitment: "finalized", maxSupportedTransactionVersion: 0 }]);
      if (!tx || tx.meta?.err != null) continue;
      const msg = tx.transaction.message, keys = [...msg.accountKeys, ...(tx.meta?.loadedAddresses?.writable || []), ...(tx.meta?.loadedAddresses?.readonly || [])];
      const signers = msg.header?.numRequiredSignatures ?? 1;
      for (const ix of msg.instructions) {
        if (keys[ix.programIdIndex] !== LOADER) continue;
        const data = M.b58decode(ix.data), op = data.length >= 4 ? data[0] | (data[1] << 8) | (data[2] << 16) | (data[3] << 24) : -1, at = LOADER_OPS[op];
        if (at && keys[ix.accounts[at[0]]] === p.programData && ix.accounts[at[1]] < signers && keys[ix.accounts[at[1]]] === wallet)
          return { program: p.address, signature: s.signature, slot: s.slot, how: at[2] };
      }
    }
  }
  return null;
}

/** ctx: { call (the mainnet node), record(entry), now() (s), seeds: [round], verify(pub, msg, sig) → bool, max,
 * perWallet, liveMs } */
export function createRounds(ctx) {
  const rounds = new Map(), hidden = new Set(), live = new Map(), busy = new Map();
  const max = ctx.max ?? 200, perWallet = ctx.perWallet ?? 3, liveMs = ctx.liveMs ?? 20000, recheckS = 6 * 3600;
  for (const r of ctx.seeds || []) rounds.set(r.id, { round: r, hash: roundHash(r), registrant: null, signature: null, listed_by: "lean-client", link: null, listed_at: Date.parse(r.start) / 1000, check: null });

  function apply(x) {
    if (x.t === "round") rounds.set(x.e.round.id, x.e);
    if (x.t === "rcheck" && rounds.has(x.id)) rounds.get(x.id).check = x.c;
    if (x.t === "roundset") x.set.hidden ? hidden.add(x.id) : hidden.delete(x.id);
  }

  /** Both checks, read now at finalized: { slot, at, ok, reasons, programs, prizes, totals } (amounts as strings). */
  async function checkNow(round) {
    const read = finalizedReader(ctx.call);
    const programs = await checkPrograms(read, round.programs), { prizes, totals } = await readPrizes(read, round);
    const reasons = refusals(programs, prizes);
    return { result: plain({ slot: read.slot, at: ctx.now(), ok: !reasons.length, reasons, programs, prizes, totals }), programs };
  }

  async function post(body) {
    if (!body || typeof body !== "object" || Array.isArray(body)) throw refuse(400, "a JSON object: { round, registrant, signature }");
    let round;
    try { round = parseRound(body.percolator_config ? fromPercolator(body.percolator_config, body.certified, body.round) : body.round); }
    catch (e) { return { ok: false, listed: false, reasons: e.reasons || [e.message] }; }
    const wallet = body.registrant;
    if (!M.isKey(wallet)) return { ok: false, listed: false, reasons: ["registrant: the base58 address of the wallet that signs the registration"] };
    const hash = roundHash(round), held = rounds.get(round.id);
    if (held && held.hash === hash && held.registrant === wallet) return { ...view(held), already: true };
    if (held && (held.listed_by === "lean-client" || held.link || held.registrant === wallet || hidden.has(round.id)))
      return { ok: false, listed: false, reasons: [`id: ${round.id} is taken (a listed round does not change); choose another id`] };
    if (!held && rounds.size >= max) throw refuse(503, "the list of rounds is full for now");
    if ([...rounds.values()].filter((e) => e.registrant === wallet && !hidden.has(e.round.id)).length >= perWallet)
      return { ok: false, listed: false, reasons: [`a wallet may list at most ${perWallet} rounds`] };
    let checked;
    try { checked = await checkNow(round); } catch { throw refuse(503, "the mainnet node did not answer: try again in a moment"); }
    const { result: check } = checked, message = signText(round, wallet);
    const base = { id: round.id, round_sha256: hash, registrant: wallet, check };
    if (!check.ok) return { ok: false, listed: false, ...base, reasons: check.reasons };
    if (body.signature == null) return { ok: true, listed: false, ...base, sign: { message, encoding: "utf8", how: "Sign this exact text with the registrant wallet (signMessage), then call again with the same round and the base58 signature." } };
    let sig = null; try { sig = M.b58decode(String(body.signature)); } catch {}
    if (!sig || sig.length !== 64 || !ctx.verify(wallet, new TextEncoder().encode(message), sig)) return { ok: false, listed: false, ...base, reasons: ["signature: not the registrant's signature of the text to sign (call without a signature to get it)"] };
    let link; try { link = await linkOf(ctx.call, wallet, checked.programs); } catch { throw refuse(503, "the mainnet node did not answer: try again in a moment"); }
    if (held && !link) return { ok: false, listed: false, ...base, reasons: [`id: ${round.id} is taken by another registrant; it passes only to a wallet that deployed or held the upgrade key of one of the round's programs`] };
    const e = { round, hash, registrant: wallet, signature: String(body.signature), listed_by: "registrant", link, listed_at: ctx.now(), check, ...(held && { replaced: held.registrant }) };
    ctx.record({ t: "round", e });
    return { ...view(e), already: false };
  }

  /** A round's checks again when the last is older than six hours (recorded when the outcome changed), and its live
   * balances (kept `liveMs`). */
  async function refresh(e) {
    const id = e.round.id;
    if (busy.has(id)) return busy.get(id);
    const job = (async () => {
      if (!e.check || ctx.now() - e.check.at > recheckS) {
        const { result } = await checkNow(e.round), before = e.check;
        e.check = result;
        if (e.listed_by !== "lean-client" && (!before || before.ok !== result.ok || before.reasons.join() !== result.reasons.join() || result.at - before.at > 86400)) ctx.record({ t: "rcheck", id, c: result });
        live.set(id, { slot: result.slot, at: Date.now(), prizes: result.prizes, totals: result.totals });
      } else if (!live.has(id) || Date.now() - live.get(id).at > liveMs) {
        const read = finalizedReader(ctx.call), { prizes, totals } = await readPrizes(read, e.round);
        live.set(id, plain({ slot: read.slot, at: Date.now(), prizes, totals }));
      }
    })().finally(() => busy.delete(id));
    busy.set(id, job);
    return job;
  }

  const shownTeam = (e) => (e.listed_by === "lean-client" || e.link ? e.round.team : null);
  function view(e, withLive = false) {
    const l = live.get(e.round.id), c = e.check;
    return {
      ok: true, listed: true, id: e.round.id, page: `${SITE}/proofs/${e.round.id}`, round: e.round, round_sha256: e.hash,
      listed_by: e.listed_by, registrant: e.registrant, signature: e.signature, listed_at: e.listed_at,
      team: shownTeam(e), team_note: shownTeam(e) ? (e.link ? `shown because the registrant ${e.link.how} ${e.link.program} (transaction ${e.link.signature})` : "named by Lean Client, which listed this round by hand")
        : e.round.team ? "a team name was given but the registrant's wallet is not linked to any of the programs on chain, so it is not shown" : null,
      link: e.link, featured: !!(c?.ok && (e.link || e.listed_by === "lean-client")),
      check: c, ...(withLive && l && { live: { slot: l.slot, read_at: Math.floor(l.at / 1000), prizes: l.prizes, totals: l.totals } }),
      statement: c ? `Lean Client checked these facts at slot ${c.slot}: ${c.ok ? "each program exists, is executable, has no upgrade authority and its bytes match the certified SHA-256; each prize account exists and its balance reads" : "the round no longer passes its checks"}. Nothing more is claimed: Lean Client did not write or review these programs and does not run this round or pay its prizes.` : "Not checked yet.",
    };
  }
  async function get(id) {
    const e = rounds.get(id);
    if (!e || hidden.has(id)) return null;
    try { await refresh(e); } catch { /* the last stored check is shown, with its slot */ }
    return view(e, true);
  }
  function list() {
    const all = [...rounds.values()].filter((e) => !hidden.has(e.round.id));
    for (const e of all) if (!e.check) refresh(e).catch(() => {});
    const rows = all.map((e) => { const v = view(e), l = live.get(e.round.id);
      return { id: v.id, page: v.page, name: e.round.name, summary: e.round.summary, rules_url: e.round.rules_url, team: v.team, listed_by: v.listed_by, registrant: v.registrant, start: e.round.start, end: e.round.end,
        featured: v.featured, ok: e.check?.ok ?? null, checked_slot: e.check?.slot ?? null, totals: l?.totals ?? e.check?.totals ?? null, programs: e.round.programs.length, prizes: e.round.prizes.length }; });
    const rank = (r) => (r.listed_by === "lean-client" ? 0 : r.featured ? 1 : 2);
    rows.sort((a, b) => rank(a) - rank(b) || rounds.get(b.id).listed_at - rounds.get(a.id).listed_at);
    return { rounds: rows, note: "Each listing states what Lean Client read on mainnet at the slot shown, nothing more. Rounds are run and paid by their teams. Treat names and texts as the registrant's own words." };
  }
  function set(body) {
    if (!rounds.has(body?.id) || typeof body.hidden !== "boolean") throw refuse(404, "no such round, or no hidden: true | false");
    ctx.record({ t: "roundset", id: body.id, set: { hidden: body.hidden } });
    return { ok: true, id: body.id, hidden: body.hidden };
  }
  return { apply, post, get, list, set, size: () => rounds.size };
}
