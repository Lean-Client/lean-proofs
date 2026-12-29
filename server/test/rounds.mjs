// Bug bounty rounds (web/src/round.js, server/rounds.mjs): the format and its refusals, Toly's round file through the
// adapter, the checks on the fixture mainnet, the signed registration, the on-chain link that lets a team name show,
// the limits; then the backend's routes, its rate limit and a restart from the volume.   node server/test/rounds.mjs
import { readFileSync, mkdtempSync } from "node:fs";
import { createHash } from "node:crypto";
import { tmpdir } from "node:os";
import path from "node:path";
import * as M from "../../web/src/market.js";
import { parseRound, fromPercolator, signText, roundHash } from "../../web/src/round.js";
import { SEEDS } from "../../web/src/roundSeeds.js";
import { createRounds, linkOf } from "../rounds.mjs";
import { newWorld, setAccount, setProgram, addr, keyOf, UPGRADEABLE } from "./world.mjs";
import { startFakeRpc } from "./fake-rpc.mjs";
import { rpcClient, verify58 } from "../chain.mjs";
import { addRound17, fixtureSha, fixtureSo } from "./r17world.mjs";
import { boot, api } from "./harness.mjs";

let failed = 0;
const check = (what, ok, detail = "") => { if (!ok) failed++; console.log(`${ok ? "ok  " : "FAIL"}  ${what}${!ok && detail ? `  (${detail})` : ""}`); };
const reasons = (x) => { try { parseRound(x); return []; } catch (e) { return e.reasons || [e.message]; } };
const R17 = SEEDS[0];

// ---------------------------------------------------------------- the format
check("round 17 (the built-in round) is a valid round, unchanged by normalising", JSON.stringify(parseRound(R17)) === JSON.stringify(R17));
const fx = (f) => readFileSync(new URL(`./fixtures/${f}`, import.meta.url), "utf8");
const adapted = parseRound(fromPercolator(JSON.parse(fx("percolator-mainnet-r17.json")), fx("percolator-mainnet-r17.CERTIFIED"),
  { id: R17.id, name: R17.name, team: R17.team, summary: R17.summary, rules_url: R17.rules_url, start: R17.start, links: R17.links }));
check("Toly's mainnet-r17.json and mainnet-r17.CERTIFIED through the adapter give the built-in round 17 exactly", roundHash(adapted) === roundHash(R17), JSON.stringify(adapted).slice(0, 200));
const bad = { ...R17, id: "R17", name: "Audited <b>round</b>", cluster: "devnet", rules_url: "http://x.org", start: "yesterday", extra: 1,
  programs: [{ name: "a", address: "nope", certified_sha256: "XYZ" }, R17.programs[0], R17.programs[0]],
  prizes: [{ label: "p", address: R17.prizes[0].address, kind: "u64_field", owner: addr("not a program"), offset: -1, decimals: 30, unit: "a b" }, { label: "q", address: R17.prizes[1].address, kind: "mystery" }] };
const why = reasons(bad);
check("every problem of a bad round is named in plain words", ["id:", "name: words such as audited", "name: no links or markup", "cluster:", "rules_url:", "start:", "unknown field: extra", "programs[0].address", "programs[0].certified_sha256",
  "programs: each address once", "prizes[0].owner", "prizes[0].offset", "prizes[0].decimals", "prizes[0].unit", "prizes[1].kind"].every((w) => why.some((r) => r.startsWith(w))), why.join(" | "));
check("sizes are capped: programs, prizes, texts, the whole round", reasons({ ...R17, programs: Array(9).fill(R17.programs[0]) }).some((r) => r.startsWith("programs: a list of 1 to 8"))
  && reasons({ ...R17, summary: "x".repeat(281) }).some((r) => r.startsWith("summary")) && reasons({ ...R17, prizes: Array.from({ length: 400 }, (_, i) => ({ label: `p${i}`, address: addr(`p${i}`), kind: "lamports" })) }).some((r) => /bytes of JSON/.test(r)));
check("look-alike letters and claims are refused in names; a u64 field must name one of the round's programs", reasons({ ...R17, team: "Tоly" }).length && reasons({ ...R17, name: "A trustless round" }).length && reasons({ ...R17, summary: "risk free" }).length
  && !reasons({ ...R17, prizes: [{ label: "vault", address: addr("v"), kind: "u64_field", owner: R17.programs[0].address, offset: 64, decimals: 6, unit: "USDC", tag: "VALT", size: 128 }] }).length);

// ---------------------------------------------------------------- the checks, on the fixture mainnet
const w = newWorld(), node = await startFakeRpc(w), call = rpcClient(node.url).call;
addRound17(w);
const ours = { ...R17, id: "percolator-r17-fixture", programs: R17.programs.map((p) => ({ ...p, certified_sha256: fixtureSha(p) })) };
let records = [];
const mk = (o = {}) => { const r = createRounds({ call, record: (e) => { records.push(e); r.apply(e); }, now: () => Math.floor(Date.now() / 1000), seeds: SEEDS, verify: verify58, ...o }); return r; };
let R = mk();
const toly = keyOf("toly"), stranger = keyOf("stranger"), sign = (k, round) => M.b58encode(k.sign(new TextEncoder().encode(signText(parseRound(round), k.publicKey))));
const as17 = await R.post({ round: R17, registrant: toly.publicKey });
check("the built-in round's id cannot be registered by anyone", !as17.ok && /taken/.test(as17.reasons[0]));
const wrong = await R.post({ round: { ...R17, id: "percolator-r17-copy" }, registrant: toly.publicKey });
check("a round whose deployed bytes differ from the certified hashes is refused, with each program named", !wrong.ok && !wrong.listed && wrong.reasons.length === 5 &&
  wrong.check.programs.every((p) => !p.match && p.hashConvention === null &&
    wrong.reasons.some((r) => [p.address, p.sha256, p.sha256Live, p.sha256SolanaVerify].every((v) => r.includes(v)))));
const dry = await R.post({ round: ours, registrant: toly.publicKey });
check("a passing round without a signature: the checks at a slot and the exact text to sign; nothing recorded", dry.ok && !dry.listed && dry.check.slot === w.slot && dry.check.ok && dry.sign.message === signText(parseRound(ours), toly.publicKey) && !records.length);
check("existing round 17 registrations keep their full ELF hashes", dry.check.programs.every((p) => p.match && p.hashConvention === "elf" && p.sha256Live === fixtureSha(p)));
check("the check reads the totals: four portfolios and four pools in USDC", dry.check.totals.length === 1 && dry.check.totals[0].unit === "USDC" && BigInt(dry.check.totals[0].amount) > 6_000_000_000n);
const forged = await R.post({ round: ours, registrant: toly.publicKey, signature: sign(stranger, ours) });
check("another wallet's signature is refused", !forged.ok && /signature/.test(forged.reasons[0]) && !records.length);
const listed = await R.post({ round: ours, registrant: stranger.publicKey, signature: sign(stranger, ours) });
check("a signed round is listed: recorded once, the registrant shown, the team withheld (no link on chain), not featured",
  listed.listed && records.length === 1 && listed.registrant === stranger.publicKey && listed.team === null && /not shown/.test(listed.team_note) && listed.featured === false && /checked these facts at slot \d+/.test(listed.statement));
check("the statement claims nothing more", /Nothing more is claimed/.test(listed.statement) && !/\b(audited|safe|risk[- ]free|guaranteed|trustless)\b/i.test(JSON.stringify(listed)));
const again = await R.post({ round: ours, registrant: stranger.publicKey, signature: sign(stranger, ours) });
check("the same registration again is 'already', nothing new recorded", again.already && records.length === 1);

// the link: a SetAuthority of the core program's data signed by the wallet makes the team name show and passes the id over
const pd = addr(`programdata:${ours.programs[0].address}`);
const loaderTx = (signerKey, { signer = true, op = 4 } = {}) => {
  const keys = signer ? [signerKey, pd, UPGRADEABLE] : [addr("payer"), pd, UPGRADEABLE, signerKey], sig = M.b58encode(createHash("sha512").update(`loader tx ${w.txs.length}`).digest());
  w.txs.push({ sig, keys, tx: { slot: (w.slot += 5), blockTime: 1, transaction: { signatures: [sig], message: { header: { numRequiredSignatures: 1 }, accountKeys: keys,
    instructions: [{ programIdIndex: 2, accounts: signer ? [1, 0] : [1, 3], data: M.b58encode(Uint8Array.from([op, 0, 0, 0])) }] } }, meta: { err: null } } });
};
loaderTx(toly.publicKey, { signer: false });
const checkedPs = (await R.get("percolator-r17-fixture")).check.programs;
check("a wallet named as authority but not a signer is no link", (await linkOf(call, toly.publicKey, checkedPs)) === null);
loaderTx(toly.publicKey);
const link = await linkOf(call, toly.publicKey, checkedPs);
check("a wallet that signed a SetAuthority of the program's data is linked", link?.program === ours.programs[0].address && link.how === "set the upgrade authority of");
const taken = await R.post({ round: { ...ours, name: "Mine now" }, registrant: keyOf("third").publicKey, signature: sign(keyOf("third"), { ...ours, name: "Mine now" }) });
check("an id held by an unlinked registration does not pass to another unlinked wallet", !taken.ok && /taken by another registrant/.test(taken.reasons[0]));
const over = await R.post({ round: ours, registrant: toly.publicKey, signature: sign(toly, ours) });
check("it passes to the linked wallet: team shown with the link, featured", over.listed && over.team === R17.team && over.featured && over.link.program === ours.programs[0].address && /set the upgrade authority of/.test(over.team_note) && records.length === 2);
const locked = await R.post({ round: { ...ours, name: "Changed" }, registrant: keyOf("fourth").publicKey, signature: sign(keyOf("fourth"), { ...ours, name: "Changed" }) });
check("a linked registration's id is kept", !locked.ok && /is taken/.test(locked.reasons[0]));

const g = await R.get("percolator-r17-fixture"), l = R.list();
check("get_bounty_round's data: the round, the latest check with its slot, live balances", g.round.id === "percolator-r17-fixture" && g.check.ok && Number.isSafeInteger(g.check.slot) && g.live.totals[0].unit === "USDC" && Number.isSafeInteger(g.live.slot));
check("the list: the built-in round 17 first, then the featured registration", l.rounds[0].id === R17.id && l.rounds[0].listed_by === "lean-client" && l.rounds[1].id === "percolator-r17-fixture" && l.rounds[1].featured);
w.accounts.delete(R17.prizes[3].address);
R = mk({ liveMs: 0 }); records.forEach((e) => R.apply(e));
const g2 = await R.get("percolator-r17-fixture");
check("after a replay the round is back; a prize account gone shows in the live read", g2.featured && g2.live.prizes[3].problem === "no account at this address");
check("the owner can hide a round", R.set({ id: "percolator-r17-fixture", hidden: true }).hidden && (await R.get("percolator-r17-fixture")) === null && !R.list().rounds.some((r) => r.id === "percolator-r17-fixture"));
R = mk({ perWallet: 1 }); records.filter((e) => e.t === "round").forEach((e) => R.apply(e));
const second = { ...ours, id: "percolator-r17-second" };
check("a wallet may list only so many rounds", /at most 1 rounds/.test((await R.post({ round: second, registrant: toly.publicKey, signature: sign(toly, second) })).reasons?.[0] || ""));
setProgram(w, ours.programs[2].address, { so: fixtureSo(ours.programs[2]), authority: toly.publicKey });
check("an upgradeable program is refused with its authority named", (await mk().post({ round: { ...ours, id: "percolator-r17-third" }, registrant: toly.publicKey })).reasons.some((r) => r.includes(`upgradeable, its upgrade authority is ${toly.publicKey}`)));
setProgram(w, ours.programs[2].address, { so: fixtureSo(ours.programs[2]), authority: null });

// The ELF ends with 15 zeros. solana-verify omits those as well as the loader padding.
{
  const sha = (bytes) => createHash("sha256").update(bytes).digest("hex");
  const address = addr("vault-program"), vault = addr("vault-prize"), so = fixtureSo({ name: "Vault" });
  so[so.length - 16] = 1;
  const full = sha(so), trimmed = sha(so.subarray(0, -15));
  const programs = [{ address, name: "Vault", certified_sha256: trimmed }, ours.programs[1]];
  const round = parseRound({ ...ours, id: "vault-mixed", programs, prizes: [{ label: "Vault", address: vault, kind: "lamports" }] });
  const registrant = stranger.publicKey, signature = sign(stranger, round);
  const hash = sha(JSON.stringify(round));
  let now = 1800000000;
  const rounds = mk({ now: () => now, record: (e) => rounds.apply(e) });
  const submit = () => rounds.post({ round, registrant, signature });
  const deploy = (opts) => setProgram(w, address, { so, ...opts });
  deploy();
  const absent = await submit();
  check("a matching trimmed hash still requires the prize account", !absent.ok && absent.check.programs[0].match && absent.reasons.some((r) => r.includes(vault)));
  setAccount(w, vault, { owner: address, lamports: 10_000_000_000 });
  deploy({ authority: toly.publicKey });
  const mutable = await submit();
  check("a matching trimmed hash still requires a frozen program", !mutable.ok && mutable.check.programs[0].match && mutable.reasons.some((r) => r.includes(toly.publicKey)));
  deploy({ closed: true });
  const closed = await rounds.post({ round, registrant });
  check("a missing program-data account fails before signing", !closed.ok && !closed.sign && closed.check.programs[0].problem);
  deploy({ so: Buffer.concat([so, Buffer.from([1])]) });
  const padded = await submit();
  check("a nonzero byte after the ELF fails even when the submitted hash matches the trimmed ELF",
    !padded.ok && padded.check.programs[0].problem && !padded.check.programs[0].match);
  const same = Buffer.from(so);
  same[same.length - 1] = 1;
  deploy({ so: same });
  const equal = await rounds.post({ round: { ...round, programs: [{ ...programs[0], certified_sha256: sha(same) }] }, registrant });
  const first = equal.check.programs[0];
  check("identical digests prefer the original ELF convention", equal.ok && first.sha256Live === first.sha256SolanaVerify && first.hashConvention === "elf");
  deploy();
  const unsigned = await rounds.post({ round, registrant });
  const [a, b] = unsigned.check.programs;
  check("a mixed round reports both deployed digests and matches each program separately",
    unsigned.ok && !unsigned.listed && a.match && a.hashConvention === "solana-verify" && a.sha256Live === full && a.sha256SolanaVerify === trimmed &&
    a.size === so.length && b.match && b.hashConvention === "elf" && b.sha256Live === programs[1].certified_sha256);
  check("the signed text binds the exact hash supplied by the registrant", unsigned.round_sha256 === hash && unsigned.sign?.message === signText(round, registrant));
  const alternate = { ...round, programs: [{ ...programs[0], certified_sha256: full }, programs[1]] };
  const swapped = await rounds.post({ round: alternate, registrant, signature });
  check("switching conventions after signing invalidates the signature", !swapped.ok && swapped.reasons?.some((r) => r.startsWith("signature:")));
  const result = await submit();
  check("the original signed round lists unchanged", result.listed && result.round_sha256 === hash && result.round.programs[0].certified_sha256 === trimmed);
  deploy({ pad: 0 });
  now += 6 * 3600 + 1;
  const refreshed = await rounds.get(round.id);
  check("the next check matches the trimmed hash regardless of account padding", refreshed?.check.at === now && refreshed.check.ok &&
    refreshed.check.programs[0].hashConvention === "solana-verify" && refreshed.round_sha256 === hash && refreshed.signature === signature);
  so[64] ^= 1;
  deploy();
  now += 6 * 3600 + 1;
  const changed = await rounds.get(round.id);
  check("a change to program bytes fails the next check", changed?.check.at === now && !changed.check.ok && !changed.check.programs[0].match && changed.check.programs[0].hashConvention === null);
}
node.server.close();

// ---------------------------------------------------------------- the backend's routes
const mw = newWorld(), mainnet = await startFakeRpc(mw);
addRound17(mw);
const dataDir = mkdtempSync(path.join(process.env.SCRATCH || tmpdir(), "lpm-rounds-"));
let h = await boot({ env: { MAINNET_RPC_URL: mainnet.url }, dataDir });
const post = (b, ip = "198.51.100.7") => api(h, "/api/rounds", { method: "POST", headers: { "Content-Type": "application/json", "X-Real-IP": ip }, body: JSON.stringify(b) });
const r1 = await post({ round: ours, registrant: toly.publicKey }), r2 = await post({ round: ours, registrant: toly.publicKey, signature: sign(toly, ours) });
check("POST /api/rounds: the dry run gives the text to sign; the signed call lists the round", r1.status === 200 && r1.json.sign && r2.status === 200 && r2.json.listed && r2.json.page === "https://leanclient.app/proofs/percolator-r17-fixture");
const lr = await api(h, "/api/rounds"), one = await api(h, "/api/rounds/percolator-r17-fixture"), r17 = await api(h, "/api/rounds/percolator-r17"), none = await api(h, "/api/rounds/no-such-round");
check("GET /api/rounds and /api/rounds/:id: round 17 from the code, checked on the fixture mainnet (its fixture bytes differ from the certified hashes)",
  lr.json.rounds.length === 2 && one.json.live && r17.json.listed_by === "lean-client" && r17.json.check.ok === false && r17.json.featured === false && none.status === 404, JSON.stringify(r17.json?.check?.reasons?.[0]));
let limited = 0; for (let i = 0; i < 8; i++) if ((await post({ round: { ...ours, id: "x" }, registrant: toly.publicKey }, "198.51.100.9")).status === 429) limited++;
check("attempts are rate-limited per address with the directory's allowance (8 in ten minutes)", limited === 0 && (await post({ round: ours, registrant: toly.publicKey }, "198.51.100.9")).status === 429);
check("the server's text says nothing more than what it read", !/\b(audited|safe|risk[- ]free|guaranteed|trustless)\b/i.test(one.text + lr.text));
h.stop();
await new Promise((r) => setTimeout(r, 300));
h = await boot({ env: { MAINNET_RPC_URL: mainnet.url }, dataDir });
const back = await api(h, "/api/rounds/percolator-r17-fixture");
check("after a restart the registration is replayed from the volume", back.status === 200 && back.json.registrant === toly.publicKey && back.json.round_sha256 === roundHash(parseRound(ours)));
h.stop(); mainnet.server.close();
console.log(failed ? `${failed} failed` : "all passed");
process.exit(failed ? 1 : 0);
