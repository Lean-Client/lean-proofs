// Outside bounty rounds on the site: rounds run by other teams ("take it" bug bounties such as Toly's percolator
// round 17), registered through Lean MCP's register_bounty_round or listed by Lean Client by hand (roundSeeds.js).
// One template renders any round at /proofs/<id>, from the registry (GET /api/rounds/<id>: the round, who listed it
// and the server's check at a slot), and checks it again here, live, from the mainnet nodes in config.js (`verify`),
// at least two of which must agree. Lean Client's own additions to a round (its deposits, a side prize) are in EXTRAS:
// never the registrant's words. Only the search for Lean Client's pool receipts (getProgramAccounts) takes the word of
// whichever nodes answer it; the receipts it finds are then read from two nodes like the rest.
import { PublicKey } from "@solana/web3.js";
import * as M from "./market.js";
import { checkPrograms, readPrizes, fmtAmount, programCode, ID } from "./round.js";
import { SEEDS } from "./roundSeeds.js";
export { programCode };

export const R17 = { ...SEEDS[0], path: "/proofs/percolator-r17" };
export const roundPath = (id) => `/proofs/${id}`;
const PCLI = "https://github.com/aeyakovenko/percolator-cli";
/** Lean Client's additions, by round id. Round 17: USDC into the insurance pools from `depositor` (found as INSR
 * receipts of the insurance program), a $LEAN side prize (Token-2022, 6 decimals) in `leanEscrow`'s token account,
 * paid by hand; the rules paraphrased from Toly's README; the note on his proof ledger. */
export const EXTRAS = {
  "percolator-r17": {
    by: "Toly (Anatoly Yakovenko)", insurance: "Gd4tR9tp52ytHpZBmFUWQtKpRmBeNvzs6hj1tJfAWEMd", vault: "5fiD8HZDYPCJAzj3uZ4Hqnt4GDV2fGYn4m52GQCj23zz",
    depositor: "FPgQsNzM9kyPYP9bVM5513mDJNbqKGLkAtirSGC9h37F", pledgeUsd: 1000,
    leanEscrow: "DD6MVUJmeAFE9786gS73217rj8Bjf1SHGcku8ratLqYL", leanPledge: 1_000_000n, leanMint: "B2HU7PEkoKmhkMhfZa5tFN3YJdwLeLq6Fg85saoo111",
    ledger: `${PCLI}/tree/main/proof-ledger`, ledgerCommit: `${PCLI}/commit/9aa6ff6`,
    rules: ["Take it: do it on mainnet, against the listed accounts. What you get out through a bug is the prize. Nothing is paid for reports.",
      "Not a win: trading gains, liquidation fees, a wrong price from Pyth, or USDC being frozen.",
      "A bug that keeps somebody from getting their money out for good earns credit, not prize money: open an issue on his repository with the transactions.",
      "Toly's team can take its own money out at any time, by the same rules and waiting times as everybody.",
      "His README warns: do not put in money that you cannot lose."],
  },
};
const TOKEN_2022 = "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb", ATA = "ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL";
export const leanAccount = (x = EXTRAS[R17.id]) => x?.leanEscrow && PublicKey.findProgramAddressSync([x.leanEscrow, TOKEN_2022, x.leanMint].map((k) => new PublicKey(k).toBuffer()), new PublicKey(ATA))[0].toBase58();

const u64 = (d, o) => new DataView(d.buffer, d.byteOffset, d.byteLength).getBigUint64(o, true);
const tag = (d) => String.fromCharCode(...d.slice(0, 4));
const key = (d, o) => M.b58encode(d.slice(o, o + 32));

/** Receipt accounts (INSR, 128 bytes) of `program` owned by `owner`, found by getProgramAccounts on any node that answers. */
export async function findReceipts(nodes, owner, program, fetchFn = fetch) {
  const filters = [{ dataSize: 128 }, { memcmp: { offset: 0, bytes: M.b58encode(new TextEncoder().encode("INSR")) } }, { memcmp: { offset: 48, bytes: owner } }];
  const got = await Promise.allSettled(nodes.map(async (u) => {
    const j = await (await fetchFn(u, { method: "POST", signal: AbortSignal.timeout(8000), headers: { "content-type": "application/json" },
      body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "getProgramAccounts", params: [program, { encoding: "base64", dataSlice: { offset: 0, length: 0 }, filters }] }) })).json();
    if (!Array.isArray(j.result)) throw Error(j.error?.message || "no answer");
    return { host: new URL(u).host, keys: j.result.map((x) => x.pubkey) };
  }));
  const ok = got.filter((g) => g.status === "fulfilled").map((g) => g.value);
  if (!ok.length) throw Error("no node answered the search for receipts");
  return { keys: [...new Set(ok.flatMap((x) => x.keys))].filter(M.isKey), hosts: ok.map((x) => x.host) };
}

/** A round's prize accounts read now, and with EXTRAS Lean Client's receipts in its pools and the $LEAN escrow:
 * { prizes, totals, deposits, searched, added, lean, at }. */
export async function readRound(read, nodes, round, fetchFn = fetch) {
  const x = EXTRAS[round.id], { prizes, totals } = await readPrizes(read, round);
  const out = { prizes, totals, deposits: [], searched: null, added: 0n, lean: null, at: Date.now() };
  if (!x) return out;
  const pools = prizes.filter((p) => p.kind === "percolator_pool" && p.amount != null);
  try {
    const found = await findReceipts(nodes, x.depositor, x.insurance, fetchFn), r = found.keys.length ? await read(found.keys) : [];
    out.searched = found.hosts;
    out.deposits = found.keys.map((k, i) => ({ k, d: r[i]?.owner === x.insurance ? r[i].data : null })).filter(({ d }) => d && d.length === 128 && tag(d) === "INSR" && key(d, 48) === x.depositor)
      .map(({ k, d }) => { const pool = pools.find((p) => p.address === key(d, 16)), shares = u64(d, 8);
        return pool && { receipt: k, pool, shares, pending: u64(d, 88), worth: pool.shares ? (shares * pool.amount) / pool.shares : 0n }; }).filter(Boolean);
  } catch { out.searched = null; }
  out.added = out.deposits.reduce((n, d) => n + d.worth, 0n);
  if (x.leanEscrow) {
    const k = leanAccount(x), [a] = await read([k]), d = a?.owner === TOKEN_2022 ? a.data : null;
    out.lean = { account: k, amount: d && d.length >= 72 && key(d, 0) === x.leanMint ? u64(d, 64) : 0n };
  }
  return out;
}

// ---------------------------------------------------------------- the page

const esc = (s) => String(s ?? "").replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
const short = (a) => `${a.slice(0, 4)}…${a.slice(-4)}`;
const acct = (a, text) => `<a href="https://solscan.io/account/${esc(a)}" target="_blank" rel="noopener"><code>${esc(text || short(a))}</code></a>`;
const txLink = (s) => `<a href="https://solscan.io/tx/${esc(s)}" target="_blank" rel="noopener"><code>${esc(short(s))}</code></a>`;
export const usd = (v) => "$" + (Number(v) / 1e6).toLocaleString("en-US", { minimumFractionDigits: 2, maximumFractionDigits: 2 });
const lean = (v) => (Number(BigInt(v) / 1_000_000n)).toLocaleString("en-US");
const out = (href, text) => `<a href="${esc(href)}" target="_blank" rel="noopener">${esc(text)} ↗</a>`;
const money = (amount, p) => (p.unit === "USDC" ? usd(amount) : `${fmtAmount(amount, p.decimals)} ${esc(p.unit)}`);
/** Totals as text: "$6,504.00", or "$12.00 + 3.50 SOL". */
export const totalText = (totals) => (totals?.length ? totals.map((t) => money(t.amount, t)).join(" + ") : "–");
const leanLine = (x, live) => (x?.leanEscrow ? `Pledged: ${lean(x.leanPledge * 1_000_000n)} $LEAN · in escrow now: ${live?.lean ? lean(live.lean.amount) : "–"} $LEAN` : "");
const by = (e, round) => (e?.team ?? (e ? null : EXTRAS[round.id]?.by)) || null;
const whoListed = (e) => (!e || e.listed_by === "lean-client" ? "Listed by Lean Client by hand." : `Registered by the wallet ${acct(e.registrant)} through Lean MCP.`);

/** A card on /bounties (`mention`: the one line on the directory's front page). `c`: { round, entry, live } */
export function cardHtml(c, mention = false) {
  const { round, entry: e, live } = c, x = EXTRAS[round.id], path = roundPath(round.id), team = by(e, round), totals = live?.totals ?? c.totals;
  if (mention) return `<span class="chip">Outside bounty</span><span>${esc(round.name)}${team ? ` · by ${esc(team.split(" (")[0])}` : ""}: live on mainnet${totals?.length ? ` · ${totalText(totals)} in the prize accounts` : ""}</span><b>Details →</b>`;
  return `<div class="ob-card card"><div class="ob-top"><span class="chip">Outside bounty</span><span class="chip">Mainnet</span><span class="note">${team ? `by ${esc(team)}` : `registered by ${esc(short(e?.registrant || ""))}`}</span>${e?.ok === false ? `<span class="chip bad">Checks fail now: see the page</span>` : ""}</div>
    <h2><a href="${path}">${esc(round.name)}</a></h2>
    <p>${x ? "Toly's perpetuals DEX on Solana holds real USDC in the accounts he lists. Whoever gets it out through a bug keeps it. Lean Client adds to the insurance pools" + (x.leanEscrow ? " and promises a $LEAN side prize." : ".") : esc(round.summary || "A bug bounty round on mainnet. The rules are the team's.")}</p>
    <dl class="ob-stats"><div><dt>In the prize accounts now</dt><dd>${totalText(totals)}</dd></div>
      ${live?.added ? `<div><dt>Added by Lean Client</dt><dd>${usd(live.added)}</dd></div>` : ""}
      ${x?.leanEscrow ? `<div><dt>Lean Client $LEAN side prize</dt><dd class="ob-small">${esc(leanLine(x, live))}</dd></div>` : ""}</dl>
    <div class="ob-links"><a class="primary" href="${path}">Rules, balances and checks →</a>${out(round.rules_url, x ? "Toly's README" : "The round's rules")}</div></div>`;
}

const yes = (ok, y, n) => `<b class="${ok ? "good" : "bad"}">${ok ? y : n}</b>`;
// Before dual-hash checks, a match always meant the full ELF.
const matchedHash = (p) => p?.match ? (p.hashConvention === "solana-verify" ? "solana-verify" : "full ELF") : null;
function hashHtml(p) {
  const line = (name, hash) => `<br><small class="note">${name} <code title="${esc(hash)}">${esc(hash.slice(0, 16))}…</code></small>`;
  const verdict = p.sha256Live ? yes(p.match, `match · ${matchedHash(p)}`, "differs") : `<b class="bad">${esc(p.problem || "not read")}</b>`;
  return verdict + line("Certified", p.sha256) + (p.sha256Live && !p.match ? line("Full ELF", p.sha256Live)
    + (p.sha256SolanaVerify ? line("solana-verify", p.sha256SolanaVerify) : "") : "");
}
function programsHtml(round, ps, err) {
  if (err) return `<div class="msg bad">${esc(err)}</div>`;
  if (!ps) return `<div class="note">Reading the ${round.programs.length} program${round.programs.length === 1 ? "" : "s"} from two nodes…</div>`;
  return `<div class="ob-scroll"><table class="t"><thead><tr><th>program</th><th>upgrade authority</th><th>bytes vs certified hash</th><th class="hide-s">size</th></tr></thead><tbody>${ps.map((p) => `<tr>
    <td><b>${esc(p.name)}</b><br>${acct(p.address)} <a href="/p/${esc(p.address)}"><small>page</small></a></td>
    <td>${p.problem && p.authority === undefined ? `<b class="bad">${esc(p.problem)}</b>` : yes(p.frozen, "none (burned)", `held by ${short(p.authority || "")}`)}</td>
    <td>${hashHtml(p)}</td>
    <td class="hide-s">${p.size ? `${p.size.toLocaleString("en-US")} bytes<br><small class="note">deployed at slot ${Number(p.slot).toLocaleString("en-US")}</small>` : "–"}</td></tr>`).join("")}</tbody></table></div>
    <p class="note">Your browser checked these programs at ${new Date().toISOString().slice(0, 16).replace("T", " ")} UTC. It compares each certified SHA-256 with both the full ELF and the <code>solana-verify</code> hash, which omits trailing zero bytes. Only zero padding may follow the ELF.</p>`;
}

function replayHtml(round, ps) {
  return round.programs.map(({ name, address, certified_sha256 }, i) => {
    const p = ps?.find((item) => item.address === address), method = matchedHash(p);
    if (!M.isKey(address) || !/^[0-9a-f]{64}$/.test(certified_sha256)) return "";
    const file = `deployed-${address.slice(0, 8)}.so`;
    const commands = [`solana program show -um ${address}    # Expect no upgrade authority`,
      `solana program dump -um ${address} ${file}`];
    if (method !== "solana-verify") commands.push(Number.isSafeInteger(p?.size) && p.size > 0
      ? `head -c ${p.size} ${file} | sha256sum` : "# Full ELF size unavailable. Run sha256sum on the original build.");
    if (method !== "full ELF") commands.push(`solana-verify get-executable-hash ${file}`);
    commands.push(`# Certified SHA-256  ${certified_sha256}`);
    return `<details class="file"${i === 0 ? " open" : ""}><summary>${esc(name)}${method ? ` · ${method}` : ""}</summary>
      <pre class="ob-pre">${esc(commands.join("\n"))}</pre></details>`;
  }).join("");
}

/** What Lean Client's server checked, and who listed the round. */
function registryHtml(e) {
  if (!e) return `<p class="note">The registry could not be read just now; the checks below are this browser's own.</p>`;
  const c = e.check;
  return `<p>${whoListed(e)} ${e.team ? `Team: <b>${esc(e.team)}</b> (${esc(e.team_note)}).` : e.team_note ? esc(e.team_note[0].toUpperCase() + e.team_note.slice(1)) + "." : ""}</p>
    <p class="msg${c?.ok ? "" : " bad"}">${esc(e.statement)}${e.link ? ` Link: ${txLink(e.link.signature)}.` : ""}</p>
    ${c && !c.ok ? `<ul class="ob-list">${c.reasons.map((r) => `<li>${esc(r)}</li>`).join("")}</ul>` : ""}
    ${e.featured ? "" : `<p class="note">Not featured on the bounties page: ${c?.ok ? "the registrant's wallet is not linked on chain to any of the round's programs." : "the round does not pass its checks."}</p>`}`;
}

/** The page. `m`: { round, entry (the registry's view, or null), live (readRound, or null), ps (programs), errs } */
export function pageHtml(m) {
  const { round, entry: e, live: s, ps, errs = {} } = m, x = EXTRAS[round.id], team = by(e, round);
  const row = (cells) => `<tr>${cells.map((c, i) => `<td${i === 3 ? ' class="hide-s"' : ""}>${c}</td>`).join("")}</tr>`;
  const prizes = errs.prizes ? `<div class="msg bad">${esc(errs.prizes)}</div>` : !s ? `<div class="note">Reading the prize accounts from two nodes…</div>` : `
    <div class="ob-scroll"><table class="t"><thead><tr><th>what</th><th>account</th><th>now</th><th class="hide-s">note</th></tr></thead><tbody>
    ${s.prizes.map((p) => row([esc(p.label), acct(p.address), p.amount == null ? `<b class="bad">${esc(p.problem)}</b>` : money(p.amount, p), esc(p.note || "")])).join("")}
    </tbody><tfoot><tr><td colspan="2"><b>Total read now</b></td><td><b>${totalText(s.totals)}</b></td><td class="hide-s"></td></tr></tfoot></table></div>
    ${x ? `<p class="note">A pool's balance is kept in its market's account (insurance, buffer); the tokens all lie in the DEX's USDC account ${acct(x.vault)}. Toly's README gives the amounts at the start.</p>` : ""}`;
  const dep = !x || !s ? "" : s.deposits.length ? `<div class="ob-scroll"><table class="t"><thead><tr><th>pool</th><th>receipt</th><th>worth now</th><th class="hide-s">shares</th></tr></thead><tbody>
      ${s.deposits.map((d) => row([esc(d.pool.label), acct(d.receipt), usd(d.worth), `${(Number(d.shares) / 1e6).toLocaleString("en-US")}${d.pending ? ` · ${(Number(d.pending) / 1e6).toLocaleString("en-US")} asked out` : ""}`])).join("")}</tbody></table></div>`
    : `<p class="msg">${s.searched ? "No deposit by Lean Client is on chain yet." : "The search for receipts could not be made just now."}</p>`;
  return `<a class="back" href="/bounties">← All bounties</a>
  <div class="bhead"><div class="row"><span class="chip">Outside bounty</span><span class="chip">Mainnet · real funds</span></div>
    <h1>${esc(round.name)}</h1>
    <p class="ob-lead">A bug bounty ${team ? `by ${esc(team)}` : "registered by an outside wallet"} on Solana mainnet. ${x ? "His programs hold real USDC in the accounts below; whoever gets it out through a bug keeps it. Lean Client did not write these programs and does not run this bounty: we added to its insurance pools" + (x.leanEscrow ? " and promise a $LEAN side prize." : ".") : `In the registrant's words: ${esc(round.summary || "(no summary)")} Lean Client did not write these programs and does not run this round or pay its prizes.`}</p>
    <div class="ob-links">${out(round.rules_url, x ? "Toly's README, round 17" : "The round's rules")}${round.links.map((l) => out(l.url, l.label)).join("")}</div></div>
  <dl class="ob-stats ob-wide card"><div><dt>In the prize accounts now</dt><dd>${s ? totalText(s.totals) : "–"}</dd></div>
    ${x ? `<div><dt>Added by Lean Client</dt><dd>${s ? (s.added ? usd(s.added) : "not yet") : "–"}</dd></div>` : ""}
    ${x?.leanEscrow ? `<div><dt>$LEAN side prize</dt><dd class="ob-small">${esc(leanLine(x, s))}</dd></div>` : ""}
    <div><dt>Since</dt><dd class="ob-small">${esc(round.start.slice(0, 16).replace("T", " "))} UTC${round.end ? ` · until ${esc(round.end.slice(0, 16).replace("T", " "))} UTC` : ""}</dd></div></dl>

  <div class="sec"><h2>What Lean Client checked</h2><div class="card panel">${registryHtml(e)}</div></div>

  <div class="sec"><h2>The rules, in short</h2><div class="card panel">
    ${x ? `<ul class="ob-list">${x.rules.map((r) => `<li>${esc(r)}</li>`).join("")}</ul>
    <p class="note">Paraphrased from the round 17 section of Toly's README; his text is what counts. ${out(round.rules_url, "Read it")}</p>`
    : `<p>The rules are the team's own, and only their text counts: ${out(round.rules_url, "read them")}. Lean Client lists what it read on chain and nothing more.</p>`}</div></div>

  <div class="sec"><h2>Prize accounts, live</h2><div class="card panel">${prizes}</div></div>

  ${x ? `<div class="sec"><h2>What Lean Client added</h2><div class="card panel">
    <p>Lean Client ${s?.deposits.length ? "added" : "is adding"} ${usd(BigInt(x.pledgeUsd) * 1_000_000n)} USDC to each of the BTC and ETH insurance pools, from ${acct(x.depositor)}. Once deposited, that money is part of what a bug-finder can take, and winning traders can draw on insurance too (a market may lend up to 50% of its pool). The shares stay Lean Client's: to leave, a holder asks, waits 2,800 slots, then takes the money, and the shares stay at risk while waiting.</p>
    ${dep}
    <p class="note">These rows are the insurance receipts owned by ${short(x.depositor)}, found on chain${s?.searched ? ` (search answered by ${esc(s.searched.join(", "))}; each receipt then read from two nodes)` : ""}. They appear here by themselves once the deposits are made.</p></div></div>` : ""}

  ${x?.leanEscrow ? `<div class="sec"><h2>Lean Client's $LEAN side prize</h2><div class="card panel">
    <p>Separate from Toly's prize: Lean Client promises ${lean(x.leanPledge * 1_000_000n)} $LEAN to whoever wins round 17 under Toly's rules, that is, gets prize money out through a bug. It is a Lean Client promise, paid by hand from the escrow wallet ${acct(x.leanEscrow)} after we check the transactions. No program pays it. To claim it, email <a href="mailto:team@leanclient.app">team@leanclient.app</a> with your transactions and the wallet to pay.</p>
    <p class="msg">${esc(leanLine(x, s))}${s?.lean ? ` · token account ${acct(s.lean.account)}` : ""}</p></div></div>` : ""}

  <div class="sec" id="programs"><h2>The programs</h2><div class="card panel">
    <p>${x ? "Toly built these five programs with lean-svm. " : ""}We check whether each deployed program matches its certified hash and whether it has an upgrade authority.</p>
    ${programsHtml(round, ps, errs.programs)}
    ${x ? `<div class="msg warn">His proof ledger's latest entry (commit ${out(x.ledgerCommit, "9aa6ff6")}, 2026-12-26) says the certified-ELF theorems were deleted and that 8 ledger rows are now WEAKER or LOST. ${out(x.ledger, "The proof ledger")}</div>` : ""}</div></div>

  <div class="sec"><h2>Check it yourself</h2><div class="card panel">
    <p>Choose a program and use the Solana CLI on mainnet. Compare the output with the certified SHA-256. Either convention can match.</p>
    ${replayHtml(round, ps)}
    <p class="note">For the full ELF, <code>head</code> keeps all bytes through the end of the section headers. Check that any remaining bytes are zero. You can also run <code>sha256sum</code> or <code>solana-verify get-executable-hash</code> directly on the <code>.so</code> from your Docker build.</p>
    ${x ? `<p class="note">To check balances, open each account in an explorer or read the markets' <code>insurance</code> (offset 368) and <code>buffer</code> (392) fields with Toly's <code>src/next/records.ts</code>. Find Lean Client's receipts with <code>getProgramAccounts</code> on the insurance program, size 128, <code>INSR</code> at 0 and ${short(x.depositor)} at 48.</p>` : ""}</div></div>`;
}

const notFound = (id) => `<a class="back" href="/bounties">← All bounties</a><div class="bhead"><h1>No such round</h1></div><div class="card panel"><p>No bug bounty round is listed as <code>${esc(id)}</code>.</p></div>`;

/** The registry's view of a round (null: the registry could not be read) and the round itself: a built-in round is
 * shown from the code when the registry is down. */
export async function loadRound(api, id) {
  let entry = null, missing = false;
  try { entry = await api(`/api/rounds/${encodeURIComponent(id)}`); } catch (e) { missing = /no such round/.test(e.message); }
  const round = entry?.round?.id === id ? entry.round : SEEDS.find((r) => r.id === id) || null;
  return { round: missing && !SEEDS.some((r) => r.id === id) ? null : round, entry: entry?.round?.id === id ? entry : null };
}
/** The featured rounds for /bounties: the registry's list (or the built-in rounds when it is down). */
export async function loadFeatured(api) {
  try {
    const j = await api("/api/rounds");
    // featured: passing rounds linked to their registrant; a round Lean Client listed by hand stays, marked when it fails
    return j.rounds.filter((r) => (r.featured || r.listed_by === "lean-client") && ID.test(r.id)).map((r) => ({ id: r.id, round: { id: r.id, name: r.name, summary: r.summary, rules_url: r.rules_url, programs: [], prizes: [] },
      entry: { team: r.team, registrant: r.registrant, listed_by: r.listed_by, ok: r.ok }, totals: r.totals }));
  } catch { return SEEDS.map((r) => ({ id: r.id, round: r, entry: null, totals: null })); }
}

// Painted into #outside (a round's page), #outsideCard (/bounties) or #outsideMention (the directory). Reads are
// kept 30 s; a round's programs are checked once a page load (frozen code cannot change).
const cache = new Map();
let featured = null;
export function showOutside(view, arg, nodes, read, api) {
  const el = document.getElementById({ outside: "outside", browse: "outsideCard", dir: "outsideMention" }[view]);
  if (!el) return;
  if (view === "outside") {
    const id = arg || R17.id;
    if (!ID.test(id)) { el.innerHTML = notFound(id); el.hidden = false; return; }
    let c = cache.get(id);
    const paint = () => { if (!el.isConnected) return; el.innerHTML = !c.loaded ? `<div class="note">Reading the round…</div>` : !c.round ? notFound(id) : pageHtml(c); el.hidden = false;
      if (c.round && /^Outside bounty/.test(document.title)) document.title = `${c.round.name} · ${document.title}`; };
    if (!c || (c.done && Date.now() - c.at > 30000)) {
      const prev = c; c = { ...prev, at: Date.now(), done: false, errs: {} }; cache.set(id, c);
      (async () => {
        if (!prev?.loaded) Object.assign(c, await loadRound(api, id), { loaded: true }); paint();
        if (!c.round) return;
        const jobs = [readRound(read, nodes, c.round).then((s) => { c.live = s; }, (e) => { c.errs.prizes = e.message; })];
        if (!c.ps) jobs.push(checkPrograms(read.finalized || read, c.round.programs).then((ps) => { c.ps = ps; }, (e) => { c.errs.programs = e.message; }));
        await Promise.all(jobs); c.done = true; paint();
      })();
    }
    paint();
    if (location.hash === "#programs" && scrolled !== location.href) { scrolled = location.href; document.getElementById("programs")?.scrollIntoView(); }
    return;
  }
  const paint = () => {
    if (!el.isConnected || !featured?.list) return;
    const list = featured.list;
    el.innerHTML = list.length ? (view === "dir" ? cardHtml(list[0], true) : list.map((c) => cardHtml(c)).join("")) : "";
    if (view === "dir" && list[0]) el.setAttribute("href", roundPath(list[0].round.id));
    el.hidden = !list.length;
  };
  if (!featured || (featured.done && Date.now() - featured.at > 30000)) {
    const f = featured = { at: Date.now(), list: featured?.list };
    (async () => {
      const list = await loadFeatured(api);
      // a round with Lean Client's additions is read here too, for them; the others show the registry's totals
      for (const c of list) if (EXTRAS[c.id]) { const seed = SEEDS.find((r) => r.id === c.id); if (seed) { c.round = { ...seed, name: c.round.name }; c.live = await readRound(read, nodes, seed).catch(() => null); } }
      f.list = list; f.done = true; paint();
    })().catch(() => { f.done = true; });
  }
  paint();
}
let scrolled = null;
