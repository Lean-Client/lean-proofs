// Outside bounty rounds (src/outsideBounty.js, src/round.js) on the fixture chain: the program check (authority, ELF
// cut, hash), the generic prize reads, round 17's Lean Client receipts and $LEAN escrow, the page rendered from the
// registry's view of round 17 and of a registered round, and the wording rules.   node web/test/outsideBounty.mjs
import { createHash } from "node:crypto";
import { newWorld, setProgram } from "../../server/test/world.mjs";
import { startFakeRpc } from "../../server/test/fake-rpc.mjs";
import { addRound17, elf, CAPITAL } from "../../server/test/r17world.mjs";
import { R17, EXTRAS, programCode, readRound, pageHtml, cardHtml, usd, loadRound, loadFeatured } from "../src/outsideBounty.js";
import { checkPrograms } from "../src/round.js";
import { rpcReader } from "../src/verify.js";
import { viewOfPath } from "../src/routes.js";

let failed = 0;
const check = (what, ok, detail = "") => { if (!ok) failed++; console.log(`${ok ? "ok  " : "FAIL"}  ${what}${!ok && detail ? ` (${detail})` : ""}`); };
const w = newWorld(), rpc = await startFakeRpc(w), nodes = [`${rpc.url}/a`, `${rpc.url}/b`], read = rpcReader(nodes, fetch, { min: 2 });
addRound17(w);
const X = EXTRAS[R17.id];

const so = elf("code "), pd = Buffer.concat([Buffer.from([3, 0, 0, 0]), Buffer.alloc(41), so, Buffer.alloc(100)]), c = programCode(pd);
check("the code is the ELF cut to its own length (its section headers end in zeros, which are kept), followed by zeros only",
  c.size === so.length && c.sha256 === createHash("sha256").update(so).digest("hex") && c.authority === null && programCode(Buffer.concat([pd, Buffer.from([1])])).problem);

let ps = await checkPrograms(read.finalized, R17.programs);
check("five programs read: no upgrade authority, and these fixture builds differ from the certified hashes", ps.length === 5 && ps.every((p) => p.frozen && p.match === false && p.size > 0));
const mixed = { ...R17, programs: R17.programs.slice(0, 3).map((p, i) => ({ ...p,
  certified_sha256: [ps[0].sha256Live, ps[1].sha256SolanaVerify, p.certified_sha256][i] })) };
const results = await checkPrograms(read.finalized, mixed.programs);
const mixedPage = pageHtml({ round: mixed, ps: results });
const blocks = [...mixedPage.matchAll(/<pre class="ob-pre">([^<]+)<\/pre>/g)].map((m) => m[1]);
check("mixed conventions show the matching method and the correct mainnet replay command for each program",
  /match · full ELF/.test(mixedPage) && /match · solana-verify/.test(mixedPage) && blocks.length === 3 &&
  blocks.every((block, i) => block.includes(mixed.programs[i].address) && block.includes(mixed.programs[i].certified_sha256)) &&
  blocks[0].includes(`head -c ${ps[0].size} `) && !blocks[0].includes("get-executable-hash") &&
  blocks[1].includes("solana-verify get-executable-hash") && !blocks[1].includes("sha256sum"));
check("a mismatch shows both deployed hashes and both replay commands",
  mixedPage.includes(`title="${ps[2].sha256Live}"`) && mixedPage.includes(`title="${ps[2].sha256SolanaVerify}"`) &&
  blocks[2]?.includes("get-executable-hash") && blocks[2].includes("sha256sum"));
const legacy = pageHtml({ round: mixed, ps: [{ ...results[0], hashConvention: undefined, sha256SolanaVerify: undefined }] });
check("older match records still use the complete ELF", legacy.includes("match · full ELF") && legacy.includes(`head -c ${ps[0].size} `));
setProgram(w, R17.programs[4].address, { so, authority: X.depositor });
ps = await checkPrograms(read.finalized, R17.programs);
check("an upgrade authority is shown as held", ps[4].frozen === false && ps[4].authority === X.depositor && /held by/.test(pageHtml({ round: R17, entry: null, live: null, ps })));

const pools = 2n * (1_647_400_000n + 647_401_000n), cash = CAPITAL.reduce((a, b) => a + b, 0n);
const s = await readRound(read, nodes, R17);
check("prize accounts: four portfolios' cash plus four pools (insurance with Lean Client's deposits), in USDC from the exchange's and the pools' mint", s.totals.length === 1 && s.totals[0].unit === "USDC" && s.totals[0].amount === cash + pools, usd(s.totals[0]?.amount ?? 0));
check("a pool's balance is its market's insurance or buffer field, by the pool's kind", s.prizes.filter((p) => p.kind === "percolator_pool").map((p) => p.pool).join() === "insurance,buffer,insurance,buffer" && s.prizes[5].amount === 647_401_000n);
check("Lean Client's receipts found and valued by share of the pool", s.deposits.length === 2 && s.added === 2_000_000_000n && s.deposits.every((d) => d.pool.pool === "insurance"));
check("the $LEAN escrow's balance is read from its Token-2022 account", s.lean.amount === 1_000_000_000_000n && /in escrow now: 1,000,000 \$LEAN/.test(cardHtml({ round: R17, entry: null, live: s })));
addRound17(w, { deposit: 0n, lean: 0n });
for (const [k, a] of w.accounts) if (a.data.subarray(0, 4).toString() === "INSR") w.accounts.delete(k);
const z = await readRound(read, nodes, R17), page = pageHtml({ round: R17, entry: null, live: z, ps });
check("before the deposits: nothing claimed; the escrow shows what it holds", z.added === 0n && z.deposits.length === 0 && /No deposit by Lean Client is on chain yet/.test(page) && !/Added by Lean Client/.test(cardHtml({ round: R17, entry: null, live: z })) && /in escrow now: 0 \$LEAN/.test(page));

// the page from the registry: round 17 as Lean Client listed it, and a round registered by an outside wallet
const statement = "Lean Client checked these facts at slot 300000000: each program exists. Nothing more is claimed.";
const r17entry = { round: R17, listed_by: "lean-client", registrant: null, team: "Toly (Anatoly Yakovenko)", team_note: "named by Lean Client, which listed this round by hand", featured: true, check: { ok: true, slot: 300000000, reasons: [] }, statement };
const p17 = pageHtml({ round: R17, entry: r17entry, live: s, ps });
check("round 17 renders from the registry: listed by Lean Client by hand, the server's slot, Toly's rules, its extras", /Listed by Lean Client by hand/.test(p17) && /slot 300000000/.test(p17) && /Percolator round 17: take it/.test(p17) && /paid by hand/.test(p17) && /WEAKER or LOST/.test(p17));
const other = { ...R17, id: "acme-round-1", name: "Acme round 1: take it", team: "Toly", summary: "Our vault holds SOL. <script>x</script>", rules_url: "https://example.org/rules", links: [] };
const otherEntry = { round: other, listed_by: "registrant", registrant: X.depositor, team: null, team_note: "a team name was given but the registrant's wallet is not linked to any of the programs on chain, so it is not shown", featured: false, check: { ok: true, slot: 7, reasons: [] }, statement };
const po = pageHtml({ round: other, entry: otherEntry, live: null, ps: null });
check("a registered round: the registrant's wallet shown, an unproven team name withheld, its text escaped, not featured, none of round 17's extras",
  po.includes(X.depositor) && /Registered by the wallet/.test(po) && !/by Toly/.test(po) && /is not shown/.test(po) && !po.includes("<script>") && /Not featured/.test(po) && !/\$LEAN|WEAKER/.test(po));
check("pages are /proofs/<round id>; a receipt hash and the old /bounties link still route as before", viewOfPath("/proofs/acme-round-1").join() === "outside,acme-round-1" && viewOfPath("/bounties/percolator-r17").join() === "outside,percolator-r17"
  && viewOfPath("/proofs/" + "a".repeat(64))[0] === "free" && viewOfPath("/proofs/percolator")[0] === "dir");
const api = (rows) => async (p) => { if (!rows) throw new Error("the backend answered 503"); if (p === "/api/rounds") return { rounds: rows }; if (p === `/api/rounds/${R17.id}`) return r17entry; throw new Error("no such round"); };
const l1 = await loadRound(api([]), R17.id), l2 = await loadRound(api(null), R17.id), l3 = await loadRound(api([]), "acme-round-9");
check("a round loads from the registry; round 17 falls back to the built-in copy when the registry is down; an unknown id is not found", l1.entry === r17entry && l2.entry === null && l2.round.id === R17.id && l3.round === null);
const f = await loadFeatured(api([{ id: "acme-round-1", name: "x", featured: false }, { id: R17.id, name: R17.name, rules_url: R17.rules_url, featured: true, listed_by: "lean-client", team: "Toly (Anatoly Yakovenko)", totals: [{ unit: "USDC", decimals: 6, amount: "6504000000" }] }]));
check("/bounties features only featured rounds, with the registry's totals", f.length === 1 && f[0].id === R17.id && /\$6,504\.00/.test(cardHtml(f[0])) && /by Toly/.test(cardHtml(f[0], true)));

const text = (p17 + po + cardHtml({ round: R17, entry: null, live: s }) + cardHtml({ round: R17, entry: null, live: s }, true)).replace(/<[^>]+>/g, " ");
check("wording: outside bounty, Toly's, lean-svm, the ledger's latest entry, a promise paid by hand; no forbidden words",
  /Outside bounty/.test(text) && /Toly/.test(text) && /lean-svm/.test(text) && /9aa6ff6/.test(text) && /WEAKER or LOST/.test(text) && /paid by hand/.test(text) && /No program pays it/.test(text)
  && !/\b(audited|safe|risk[- ]free|guaranteed|trustless)\b/i.test(text));
rpc.server?.close?.();
console.log(failed ? `${failed} failed` : "all passed");
process.exit(failed ? 1 : 0);
