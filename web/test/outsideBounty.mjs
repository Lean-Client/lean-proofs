// The featured outside bounty (src/outsideBounty.js) on the fixture chain: the program check (authority, ELF cut,
// hash), the prize reads, Lean Client's receipts and $LEAN escrow, and the wording rules.   node web/test/outsideBounty.mjs
import { createHash } from "node:crypto";
import { newWorld, setProgram } from "../../server/test/world.mjs";
import { startFakeRpc } from "../../server/test/fake-rpc.mjs";
import { addRound17, elf } from "../../server/test/r17world.mjs";
import { R17, programCode, checkPrograms, readPrizes, pageHtml, cardHtml, usd } from "../src/outsideBounty.js";
import { rpcReader } from "../src/verify.js";

let failed = 0;
const check = (what, ok, detail = "") => { if (!ok) failed++; console.log(`${ok ? "ok  " : "FAIL"}  ${what}${!ok && detail ? ` (${detail})` : ""}`); };
const w = newWorld(), rpc = await startFakeRpc(w), nodes = [`${rpc.url}/a`, `${rpc.url}/b`], read = rpcReader(nodes, fetch, { min: 2 });
addRound17(w);

const so = elf("code "), pd = Buffer.concat([Buffer.from([3, 0, 0, 0]), Buffer.alloc(41), so, Buffer.alloc(100)]), c = programCode(pd);
check("the code is the ELF cut to its own length (its section headers end in zeros, which are kept), followed by zeros only",
  c.size === so.length && c.sha256 === createHash("sha256").update(so).digest("hex") && c.authority === null && programCode(Buffer.concat([pd, Buffer.from([1])])).problem);

let ps = await checkPrograms(read.finalized);
check("five programs read: no upgrade authority, and these fixture builds differ from the certified hashes", ps.length === 5 && ps.every((p) => p.frozen && p.match === false && p.size > 0));
setProgram(w, R17.programs[4].address, { so, authority: R17.depositor });
ps = await checkPrograms(read.finalized);
check("an upgrade authority is shown as held", ps[4].frozen === false && ps[4].authority === R17.depositor && /held by/.test(pageHtml(null, ps)));

const s = await readPrizes(read, nodes);
check("prize accounts: four portfolios' cash plus four pools (insurance with Lean Client's deposits)", s.total === 155_495_895n + 9_396_463n + 7_948_884n + 3_449_723_340n + 2n * (1_647_400_000n + 647_401_000n), usd(s.total));
check("Lean Client's receipts found and valued by share of the pool", s.deposits.length === 2 && s.added === 2_000_000_000n && s.deposits.every((d) => d.pool.kind === "insurance"));
check("the $LEAN escrow's balance is read from its Token-2022 account", s.lean.amount === 1_000_000_000_000n && /in escrow now: 1,000,000 \$LEAN/.test(cardHtml(s)));
addRound17(w, { deposit: 0n, lean: 0n });
for (const m of R17.markets) for (const [k, a] of w.accounts) if (a.data.subarray(0, 4).toString() === "INSR") w.accounts.delete(k);
const z = await readPrizes(read, nodes), page = pageHtml(z, ps);
check("before the deposits: nothing claimed; the escrow shows what it holds", z.added === 0n && z.deposits.length === 0 && /No deposit by Lean Client is on chain yet/.test(page) && !/Added by Lean Client/.test(cardHtml(z)) && /in escrow now: 0 \$LEAN/.test(page));
const text = (pageHtml(s, ps) + cardHtml(s) + cardHtml(s, true)).replace(/<[^>]+>/g, " ");
check("wording: outside bounty, Toly's, lean-svm, the ledger's latest entry, a promise paid by hand; no forbidden words",
  /Outside bounty/.test(text) && /Toly/.test(text) && /lean-svm/.test(text) && /9aa6ff6/.test(text) && /WEAKER or LOST/.test(text) && /paid by hand/.test(text) && /No program pays it/.test(text)
  && !/\b(audited|safe|risk[- ]free|guaranteed|trustless)\b/i.test(text));
rpc.close?.();
console.log(failed ? `${failed} failed` : "all passed");
process.exit(failed ? 1 : 0);
