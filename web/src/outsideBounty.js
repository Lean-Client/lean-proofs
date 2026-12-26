// An outside bounty featured on the site: Toly's percolator round 17 (github.com/aeyakovenko/percolator-cli, README,
// the ROUND block of 2026-12-25). Not ours: his programs (built with lean-svm), his rules, his money. Lean Client adds
// to its insurance pools and promises a $LEAN side prize, paid by hand. Everything shown as live is read here from the
// mainnet nodes in config.js (`verify`), at least two of which must agree; only the search for Lean Client's pool
// receipts (getProgramAccounts) takes the word of whichever nodes answer it, and the receipts it finds are then read
// from two nodes like the rest. Layouts: percolator-cli src/next/records.ts.
import { PublicKey } from "@solana/web3.js";
import * as M from "./market.js";

const REPO = "https://github.com/aeyakovenko/percolator-cli";
export const R17 = {
  path: "/proofs/percolator-r17",
  url: "https://leanclient.app/proofs/percolator-r17",
  readme: `${REPO}#readme`,
  ledger: `${REPO}/tree/main/proof-ledger`, ledgerCommit: `${REPO}/commit/9aa6ff6`,
  programs: [
    ["Core (the DEX)", "5wKJyhyfQg7gWXkk6s8pMCCLBAFwzXJgsDNozaDDsGcp", "02ac408ab31285572d2da7a64c628ac7b5432a99470f1c15376c1e3853fc26bf"],
    ["Insurance pools", "Gd4tR9tp52ytHpZBmFUWQtKpRmBeNvzs6hj1tJfAWEMd", "c6ecb9d0f9c31bd3c69146a7e0e39c1c6e47f2a044c013ca5901531385fe18ec"],
    ["Reward auctions", "9rTjz8B1BMDeppTZprA8NPGUEL5oNWex7D7drwd4XZez", "231e8039199b84627341254749da1030d07b1456c539266606598c5321f47b5a"],
    ["Oracle adapter", "9Lcm7g1dEnyxr1d2LMoaKiU98tMZfBLhHwAiYfTERn1D", "99bd4b17936941b51f25f30bbf4420c2120f8bb5f1cf3ce20e9fded940f1ff64"],
    ["PropAMM (market maker)", "4WTUSzX5NFGt2v7vwQhrhBCjHSN8C9vWdXFrNQR5NFmR", "18e67cde02b55ef02ceba9f6ab7dbaf67dcd6f055a2bb4af208f08885d1227bd"],
  ].map(([name, address, sha256]) => ({ name, address, sha256 })),
  markets: [
    { symbol: "BTC", market: "CxAoBc5mTAE3VcUx5ZryAwkXLX7zf2GBkcBiqyR9Nt8w", insurance: "J7ZQ9jJCm24LekawJW2Qc4q5js8s59Pf77Qh5bcYjib4", buffer: "2J7cABMLpN1RCB2xk7ZyNU5c7eWN6BLwg8jWGqe2PjXL" },
    { symbol: "ETH", market: "8iK7WHxgPLoRr5w8WvQ3JTBGDYvhTk4L8LDqm7rcsfFk", insurance: "Bmf9bGAttVm8mQgoRMpzaN46hwGhtbh6dzvUuDk8mxVY", buffer: "4tykzQeecrd7xAEyK1yNke4jNyqM4aaaAnjCeWhonNhN" },
  ],
  portfolios: [
    ["A trader with two markets", "AR4X6d2ixxLVp9uG8juicPkZ22RS3LxkSpeXfzhxaKuY"],
    ["A trader with one market", "8wbJ6rWi6oNMd4jk33YTLBLzCHRTT3BzqpVYeR8t5aQw"],
    ["A trader with one market", "6v5LYV7jQ5hKASsCjVwUwvrfVuwxTFQRfqSSx2rAVKam"],
    ["The market maker", "G8oHVXDFBgr4KzJo8xUsCZ8yCK7HKkpGnjPz2Epr4VMD"],
  ],
  vault: "5fiD8HZDYPCJAzj3uZ4Hqnt4GDV2fGYn4m52GQCj23zz",
  // Lean Client's insurance deposits: the receipts this wallet owns
  depositor: "FPgQsNzM9kyPYP9bVM5513mDJNbqKGLkAtirSGC9h37F", pledgeUsd: 1000,
  // Lean Client's side prize: $LEAN (Token-2022, 6 decimals) in this escrow wallet's token account. null: render nothing.
  leanEscrow: "DD6MVUJmeAFE9786gS73217rj8Bjf1SHGcku8ratLqYL", leanPledge: 1_000_000n,
  leanMint: "B2HU7PEkoKmhkMhfZa5tFN3YJdwLeLq6Fg85saoo111",
};
const TOKEN_2022 = "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb", ATA = "ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL", LOADER = "BPFLoaderUpgradeab1e11111111111111111111111";
export const leanAccount = (owner = R17.leanEscrow) => owner && PublicKey.findProgramAddressSync([owner, TOKEN_2022, R17.leanMint].map((k) => new PublicKey(k).toBuffer()), new PublicKey(ATA))[0].toBase58();

const u64 = (d, o) => new DataView(d.buffer, d.byteOffset, d.byteLength).getBigUint64(o, true);
const tag = (d) => String.fromCharCode(...d.slice(0, 4));
const key = (d, o) => M.b58encode(d.slice(o, o + 32));

/** A program-data account's bytes → { authority (null: none), slot, code, sha256, problem }. The code is the ELF after
 * the 45-byte header, cut to the ELF's own length (its section headers end it); what follows must be zeros. (Cutting
 * every trailing zero instead would cut the ELF's own last zeros: round 17's files end with 15 of them.) */
export function programCode(d) {
  if (!d || d.length < 45 + 64 || new DataView(d.buffer, d.byteOffset).getUint32(0, true) !== 3) return { problem: "not a program-data account" };
  const elf = d.subarray(45), v = new DataView(elf.buffer, elf.byteOffset, elf.byteLength);
  const end = Number(v.getBigUint64(0x28, true)) + v.getUint16(0x3a, true) * v.getUint16(0x3c, true);
  const authority = d[12] ? key(d, 13) : null, slot = u64(d, 4);
  if (tag(elf) !== "\x7fELF" || end > elf.length || !elf.subarray(end).every((x) => x === 0)) return { authority, slot, problem: "the bytes are not one ELF followed by zeros" };
  return { authority, slot, size: end, sha256: M.hex(M.sha256(elf.subarray(0, end))) };
}

/** Each program read and checked: { ...program, authority, frozen, match, sha256Live, size, slot, problem }. */
export async function checkPrograms(read) {
  const ps = R17.programs, accts = await read(ps.map((p) => p.address));
  const pds = accts.map((a) => (a?.owner === LOADER && a.executable && a.data.length >= 36 && new DataView(a.data.buffer, a.data.byteOffset).getUint32(0, true) === 2 ? key(a.data, 4) : null));
  const datas = await read(pds.filter(Boolean)), byPd = new Map(pds.filter(Boolean).map((k, i) => [k, datas[i]]));
  return ps.map((p, i) => {
    const pd = pds[i], acc = pd && byPd.get(pd);
    if (!pd || acc?.owner !== LOADER) return { ...p, problem: "not an executable program of the upgradeable loader" };
    const c = programCode(acc.data);
    return { ...p, programData: pd, authority: c.authority, frozen: c.authority === null, slot: c.slot, size: c.size, sha256Live: c.sha256, match: c.sha256 === p.sha256, problem: c.problem };
  });
}

/** Receipt accounts (INSR, 128 bytes) owned by `owner`, found by getProgramAccounts on any node that answers it. */
export async function findReceipts(nodes, owner, fetchFn = fetch) {
  const filters = [{ dataSize: 128 }, { memcmp: { offset: 0, bytes: M.b58encode(new TextEncoder().encode("INSR")) } }, { memcmp: { offset: 48, bytes: owner } }];
  const got = await Promise.allSettled(nodes.map(async (u) => {
    const j = await (await fetchFn(u, { method: "POST", signal: AbortSignal.timeout(8000), headers: { "content-type": "application/json" },
      body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "getProgramAccounts", params: [R17.programs[1].address, { encoding: "base64", dataSlice: { offset: 0, length: 0 }, filters }] }) })).json();
    if (!Array.isArray(j.result)) throw Error(j.error?.message || "no answer");
    return { host: new URL(u).host, keys: j.result.map((x) => x.pubkey) };
  }));
  const ok = got.filter((g) => g.status === "fulfilled").map((g) => g.value);
  if (!ok.length) throw Error("no node answered the search for receipts");
  return { keys: [...new Set(ok.flatMap((x) => x.keys))].filter(M.isKey), hosts: ok.map((x) => x.host) };
}

/** The prize accounts, pools, Lean Client's receipts and $LEAN escrow, as read now. Amounts in USDC base units. */
export async function readPrizes(read, nodes, fetchFn = fetch) {
  const lean = leanAccount(), mk = R17.markets, pf = R17.portfolios.map((p) => p[1]);
  const list = [...mk.map((m) => m.market), ...mk.flatMap((m) => [m.insurance, m.buffer]), ...pf, ...(lean ? [lean] : [])];
  const core = R17.programs[0].address, ins = R17.programs[1].address;
  const a = await read(list), at = (k, owner = core) => (a[list.indexOf(k)]?.owner === owner ? a[list.indexOf(k)] : null);
  const markets = mk.map((m) => {
    const d = at(m.market)?.data, p = (k) => at(k, ins)?.data;
    if (!d || tag(d) !== "MKTP" || d.length !== 456) throw Error(`the ${m.symbol} market is not readable`);
    const pool = (k, kind, value) => ({ address: k, kind, value, shares: p(k) && tag(p(k)) === "INSP" ? u64(p(k), 16) : 0n });
    return { ...m, status: d[4], fronted: u64(d, 384), pools: [pool(m.insurance, "insurance", u64(d, 368)), pool(m.buffer, "buffer", u64(d, 392))] };
  });
  const portfolios = R17.portfolios.map(([what, k]) => {
    const d = at(k)?.data, ok = d && tag(d) === "PFLO" && d.length === 904;
    return { what, address: k, capital: ok ? u64(d, 104) : 0n, legs: ok ? Array.from({ length: 8 }, (_, i) => d[136 + i * 96]).filter(Boolean).length : 0, gone: !ok };
  });
  const pools = markets.flatMap((m) => m.pools.map((p) => ({ ...p, symbol: m.symbol })));
  let deposits = [], searched = null;
  try {
    const found = await findReceipts(nodes, R17.depositor, fetchFn), r = found.keys.length ? await read(found.keys) : [];
    searched = found.hosts;
    deposits = found.keys.map((k, i) => ({ k, d: r[i]?.owner === ins ? r[i].data : null })).filter(({ d }) => d && d.length === 128 && tag(d) === "INSR" && key(d, 48) === R17.depositor)
      .map(({ k, d }) => { const pool = pools.find((p) => p.address === key(d, 16)), shares = u64(d, 8);
        return pool && { receipt: k, pool, shares, pending: u64(d, 88), worth: pool.shares ? (shares * pool.value) / pool.shares : 0n }; }).filter(Boolean);
  } catch { searched = null; }
  const la = lean && at(lean, TOKEN_2022)?.data;
  return { markets, portfolios, pools, deposits, searched, lean: lean ? { account: lean, amount: la && la.length >= 72 && key(la, 0) === R17.leanMint ? u64(la, 64) : 0n } : null,
    total: portfolios.reduce((n, p) => n + p.capital, 0n) + pools.reduce((n, p) => n + p.value, 0n), added: deposits.reduce((n, x) => n + x.worth, 0n), at: Date.now() };
}

// ---------------------------------------------------------------- the page

const esc = (s) => String(s ?? "").replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
const short = (a) => `${a.slice(0, 4)}…${a.slice(-4)}`;
const acct = (a, text) => `<a href="https://solscan.io/account/${a}" target="_blank" rel="noopener"><code>${esc(text || short(a))}</code></a>`;
export const usd = (v) => "$" + (Number(v) / 1e6).toLocaleString("en-US", { minimumFractionDigits: 2, maximumFractionDigits: 2 });
const lean = (v) => (Number(v / 1_000_000n)).toLocaleString("en-US");
const out = (href, text) => `<a href="${href}" target="_blank" rel="noopener">${text} ↗</a>`;
const leanLine = (s) => R17.leanEscrow ? `Pledged: ${lean(R17.leanPledge * 1_000_000n)} $LEAN · in escrow now: ${s?.lean ? lean(s.lean.amount) : "–"} $LEAN` : "";

/** The featured card at the top of /bounties (`mention`: the one line on the directory's front page). */
export function cardHtml(s, mention = false) {
  if (mention) return `<span class="chip">Outside bounty</span><span>Toly's percolator round 17 is live on mainnet: take it${s ? ` · ${usd(s.total)} in the prize accounts` : ""}</span><b>Details →</b>`;
  return `<div class="ob-card card"><div class="ob-top"><span class="chip">Outside bounty</span><span class="chip">Mainnet</span><span class="note">by Toly (Anatoly Yakovenko)</span></div>
    <h2><a href="${R17.path}">Percolator round 17: take it</a></h2>
    <p>Toly's perpetuals DEX on Solana holds real USDC in the accounts he lists. Whoever gets it out through a bug keeps it. Lean Client adds to the insurance pools${R17.leanEscrow ? " and promises a $LEAN side prize" : ""}.</p>
    <dl class="ob-stats"><div><dt>In the prize accounts now</dt><dd>${s ? usd(s.total) : "–"}</dd></div>
      ${s?.added ? `<div><dt>Added by Lean Client</dt><dd>${usd(s.added)}</dd></div>` : ""}
      ${R17.leanEscrow ? `<div><dt>Lean Client $LEAN side prize</dt><dd class="ob-small">${esc(leanLine(s))}</dd></div>` : ""}</dl>
    <div class="ob-links"><a class="primary" href="${R17.path}">Rules, balances and checks →</a>${out(R17.readme, "Toly's README")}</div></div>`;
}

const yes = (ok, y, n) => `<b class="${ok ? "good" : "bad"}">${ok ? y : n}</b>`;
function programsHtml(ps, err) {
  if (err) return `<div class="msg bad">${esc(err)}</div>`;
  if (!ps) return `<div class="note">Reading the five programs from two nodes…</div>`;
  return `<div class="ob-scroll"><table class="t"><thead><tr><th>program</th><th>upgrade authority</th><th>bytes vs certified hash</th><th class="hide-s">size</th></tr></thead><tbody>${ps.map((p) => `<tr>
    <td><b>${esc(p.name)}</b><br>${acct(p.address)} <a href="/p/${p.address}"><small>page</small></a></td>
    <td>${p.problem && p.authority === undefined ? `<b class="bad">${esc(p.problem)}</b>` : yes(p.frozen, "none (burned)", `held by ${short(p.authority || "")}`)}</td>
    <td>${p.sha256Live ? yes(p.match, "match", "differs") : `<b class="bad">${esc(p.problem || "not read")}</b>`}<br><small class="note"><code title="${p.sha256}">${p.sha256.slice(0, 16)}…</code> certified${p.sha256Live && !p.match ? `, <code title="${p.sha256Live}">${p.sha256Live.slice(0, 16)}…</code> on chain` : ""}</small></td>
    <td class="hide-s">${p.size ? `${p.size.toLocaleString("en-US")} bytes<br><small class="note">deployed at slot ${Number(p.slot).toLocaleString("en-US")}</small>` : "–"}</td></tr>`).join("")}</tbody></table></div>
    <p class="note">Checked in this browser just now (${new Date().toISOString().slice(0, 16).replace("T", " ")} UTC): each program account names its program data; the program data's upgrade authority is read, and the bytes after its 45-byte header, cut to the ELF's own length (the rest must be zeros), are hashed with SHA-256 and compared with the hash in Toly's README.</p>`;
}

/** The detail page: `s` the prizes (null: not read yet), `ps` the programs, `errs` { prizes, programs }. */
export function pageHtml(s, ps, errs = {}) {
  const row = (cells) => `<tr>${cells.map((c, i) => `<td${i === 3 ? ' class="hide-s"' : ""}>${c}</td>`).join("")}</tr>`;
  const prizes = errs.prizes ? `<div class="msg bad">${esc(errs.prizes)}</div>` : !s ? `<div class="note">Reading the prize accounts from two nodes…</div>` : `
    <div class="ob-scroll"><table class="t"><thead><tr><th>what</th><th>account</th><th>USDC now</th><th class="hide-s">note</th></tr></thead><tbody>
    ${s.portfolios.map((p) => row([esc(p.what), acct(p.address), usd(p.capital), p.gone ? "closed" : `cash in the portfolio; ${p.legs} open position${p.legs === 1 ? "" : "s"}, whose gains and losses are not counted here`])).join("")}
    ${s.pools.map((p) => row([`${p.symbol} ${p.kind} pool`, acct(p.address), usd(p.value), p.kind === "insurance" && s.markets.find((m) => m.symbol === p.symbol).fronted ? `${usd(s.markets.find((m) => m.symbol === p.symbol).fronted)} lent to winners now` : `${(Number(p.shares) / 1e6).toLocaleString("en-US")} shares`])).join("")}
    </tbody><tfoot><tr><td colspan="2"><b>Total read now</b></td><td><b>${usd(s.total)}</b></td><td class="hide-s"></td></tr></tfoot></table></div>
    <p class="note">A pool's balance is kept in its market's account (insurance, buffer); the tokens all lie in the DEX's USDC account ${acct(R17.vault)}. Toly's README gives the amounts at the start.</p>`;
  const dep = !s ? "" : s.deposits.length ? `<div class="ob-scroll"><table class="t"><thead><tr><th>pool</th><th>receipt</th><th>worth now</th><th class="hide-s">shares</th></tr></thead><tbody>
      ${s.deposits.map((d) => row([`${d.pool.symbol} ${d.pool.kind}`, acct(d.receipt), usd(d.worth), `${(Number(d.shares) / 1e6).toLocaleString("en-US")}${d.pending ? ` · ${(Number(d.pending) / 1e6).toLocaleString("en-US")} asked out` : ""}`])).join("")}</tbody></table></div>`
    : `<p class="msg">${s.searched ? "No deposit by Lean Client is on chain yet." : "The search for receipts could not be made just now."}</p>`;
  return `<a class="back" href="/bounties">← All bounties</a>
  <div class="bhead"><div class="row"><span class="chip">Outside bounty</span><span class="chip">Mainnet · real funds</span></div>
    <h1>Percolator round 17: take it</h1>
    <p class="ob-lead">A bug bounty by Toly (Anatoly Yakovenko) on Solana mainnet. His programs hold real USDC in the accounts below; whoever gets it out through a bug keeps it. Lean Client did not write these programs and does not run this bounty: we added to its insurance pools${R17.leanEscrow ? " and promise a $LEAN side prize" : ""}.</p>
    <div class="ob-links">${out(R17.readme, "Toly's README, round 17")}${out(REPO, "percolator-cli")}</div></div>
  <dl class="ob-stats ob-wide card"><div><dt>In the prize accounts now</dt><dd>${s ? usd(s.total) : "–"}</dd></div>
    <div><dt>Added by Lean Client</dt><dd>${s ? (s.added ? usd(s.added) : "not yet") : "–"}</dd></div>
    ${R17.leanEscrow ? `<div><dt>$LEAN side prize</dt><dd class="ob-small">${esc(leanLine(s))}</dd></div>` : ""}</dl>

  <div class="sec"><h2>The rules, in short</h2><div class="card panel">
    <ul class="ob-list"><li>Take it: do it on mainnet, against the listed accounts. What you get out through a bug is the prize. Nothing is paid for reports.</li>
      <li>Not a win: trading gains, liquidation fees, a wrong price from Pyth, or USDC being frozen.</li>
      <li>A bug that keeps somebody from getting their money out for good earns credit, not prize money: open an issue on his repository with the transactions.</li>
      <li>Toly's team can take its own money out at any time, by the same rules and waiting times as everybody.</li>
      <li>His README warns: do not put in money that you cannot lose.</li></ul>
    <p class="note">Paraphrased from the round 17 section of Toly's README; his text is what counts. ${out(R17.readme, "Read it")}</p></div></div>

  <div class="sec"><h2>Prize accounts, live</h2><div class="card panel">${prizes}</div></div>

  <div class="sec"><h2>What Lean Client added</h2><div class="card panel">
    <p>Lean Client ${s?.deposits.length ? "added" : "is adding"} ${usd(BigInt(R17.pledgeUsd) * 1_000_000n)} USDC to each of the BTC and ETH insurance pools, from ${acct(R17.depositor)}. Once deposited, that money is part of what a bug-finder can take, and winning traders can draw on insurance too (a market may lend up to 50% of its pool). The shares stay Lean Client's: to leave, a holder asks, waits 2,800 slots, then takes the money, and the shares stay at risk while waiting.</p>
    ${dep}
    <p class="note">These rows are the insurance receipts owned by ${short(R17.depositor)}, found on chain${s?.searched ? ` (search answered by ${esc(s.searched.join(", "))}; each receipt then read from two nodes)` : ""}. They appear here by themselves once the deposits are made.</p></div></div>

  ${R17.leanEscrow ? `<div class="sec"><h2>Lean Client's $LEAN side prize</h2><div class="card panel">
    <p>Separate from Toly's prize: Lean Client promises ${lean(R17.leanPledge * 1_000_000n)} $LEAN to whoever wins round 17 under Toly's rules, that is, gets prize money out through a bug. It is a Lean Client promise, paid by hand from the escrow wallet ${acct(R17.leanEscrow)} after we check the transactions. No program pays it. To claim it, email <a href="mailto:team@leanclient.app">team@leanclient.app</a> with your transactions and the wallet to pay.</p>
    <p class="msg">${esc(leanLine(s))}${s?.lean ? ` · token account ${acct(s.lean.account)}` : ""}</p></div></div>` : ""}

  <div class="sec" id="programs"><h2>The programs</h2><div class="card panel">
    <p>These five programs are Toly's, built with lean-svm. We checked two things here, live: that the deployed bytes match the hashes his README certifies, and that their upgrade keys are burned. We claim nothing more about them.</p>
    ${programsHtml(ps, errs.programs)}
    <div class="msg warn">His proof ledger's latest entry (commit ${out(R17.ledgerCommit, "9aa6ff6")}, 2026-12-26) says the certified-ELF theorems were deleted and that 8 ledger rows are now WEAKER or LOST. ${out(R17.ledger, "The proof ledger")}</div></div></div>

  <div class="sec"><h2>Check it yourself</h2><div class="card panel">
    <p>With the Solana CLI on mainnet, for each program address above:</p>
    <pre class="ob-pre">solana program show -um 5wKJyhyfQg7gWXkk6s8pMCCLBAFwzXJgsDNozaDDsGcp    # Authority: none
solana program dump -um 5wKJyhyfQg7gWXkk6s8pMCCLBAFwzXJgsDNozaDDsGcp core.so
sha256sum core.so    # 02ac408a…, the hash in Toly's README</pre>
    <p class="note">Round 17's program data is exactly the ELF, so the dump hashes as it is. If a dump is longer, cut it to the ELF's length, not at the last non-zero byte: these files end with zero bytes of their own. The balances: open each account in an explorer, or read the markets' <code>insurance</code> (offset 368) and <code>buffer</code> (392) fields with Toly's <code>src/next/records.ts</code>. Lean Client's receipts: <code>getProgramAccounts</code> on the insurance program, size 128, <code>INSR</code> at 0 and ${short(R17.depositor)} at 48.</p></div></div>`;
}

// Painted into #outside (the page), #outsideCard (/bounties) or #outsideMention (the directory); reads are shared
// and kept 30 s; the programs are checked once a page load (their code cannot change: no upgrade authority).
let prizes = null, programs = null;
export function showOutside(view, nodes, read) {
  const el = document.getElementById({ outside: "outside", browse: "outsideCard", dir: "outsideMention" }[view]);
  if (!el) return;
  const paint = () => { el.innerHTML = view === "outside" ? pageHtml(prizes?.s, programs?.ps, { prizes: !prizes?.s && prizes?.err, programs: programs?.err }) : cardHtml(prizes?.s, view === "dir"); el.hidden = false; };
  const load = (cur, f, set) => f().then((v) => set(v, null), (e) => set(null, e.message)).then(() => { if (cur.isConnected) paint(); });
  if (!prizes || (prizes.done && Date.now() - prizes.at > 30000)) {
    const p = prizes = { at: Date.now(), s: prizes?.s };
    load(el, () => readPrizes(read, nodes), (s, err) => Object.assign(p, s ? { s, err } : { err }, { done: true }));
  }
  if (view === "outside" && (!programs || programs.err)) {
    const p = programs = {};
    load(el, () => checkPrograms(read.finalized || read), (ps, err) => Object.assign(p, { ps, err }));
  }
  paint();
  if (view === "outside" && location.hash === "#programs" && scrolled !== location.href) { scrolled = location.href; document.getElementById("programs")?.scrollIntoView(); }
}
let scrolled = null;
