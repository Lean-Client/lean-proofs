// What the launch pages check for themselves, and every launch transaction they build (the site's model, verify.js
// and farmverify.js): the launch programs are pinned per cluster in config.js (`launches`), never taken from the
// backend; every account is read through the nodes the page asks directly (`rpcReader`: all asked, the answers must
// agree); a launch must belong to a pinned program whose build calls the venue the launch names; its vault must be the
// token account of the authority its own address derives; a receipt must be the program's, of this launch and of
// this wallet; token accounts are the associated ones, derived here. What the page showed is only compared.
import { AddressLookupTableAccount, AddressLookupTableProgram, Keypair, PublicKey, Transaction, TransactionInstruction, TransactionMessage, VersionedTransaction } from '@solana/web3.js';
import { Buffer } from 'buffer';
import * as M from './market.js';
import * as F from './farm.js';
import * as L from './launch.js';
import { PUMP, samePump, pumpAddresses } from './pump.js';
import { pumpProgram, readPump } from './pumpRead.js';
import { pumpBuild } from './pumpBuild.js';
import * as LM from './launchmint.js';
import { VENUE_V2, V2_AMM, verifyV2, announceV2, isV2FeeBuild } from './ammV2.js';
import { requireQuoteCollection } from './ammV2Fees.js';
import { addTokenHook, addQuoteHook } from './creatorHook.js';
import { inspectCreatorMint, netAmount } from './creatorToken.js';
import { quoteBuilds } from "./quoteBuilds.js";
import {extendedQuoteBuilds} from "./extendedQuoteBuilds.js";
import {inspectQuote,readQuote,venueIssue,quoteLabel,quoteNet,quotePolicy} from "./raiseToken.js";
import { instantBuilds } from './instantBuilds.js';
import { splitBuilds } from './splitBuilds.js';
import { mintOf } from './farmverify.js';
import { checkRecord } from './verify.js';

const fail = (m) => { throw new Error(m); };
export const CLOCK = 'SysvarC1ock11111111111111111111111111111111';
const LOADER_UPG = 'BPFLoaderUpgradeab1e11111111111111111111111', LOADER_V2 = 'BPFLoader2111111111111111111111111111111111';
const VENUE_KEYS = { dlmm: 5, amm: L.VENUE.amm, cpmm: L.VENUE.cpmm, damm: L.VENUE.damm, ammV2Fees: VENUE_V2, ammV2: VENUE_V2 };

// ---------------------------------------------------------------- what the pages add to the program's module

export const SOL = 0, USDC = 1, AMM = 1, CPMM = 2, DAMM = 3, DLMM = 5, AMM_V2 = VENUE_V2, PRESALE = 1, POOL = 2, TEAM = 3, PROTOCOL = 4;
export const VENUES = { 1: 'Lean AMM', 2: 'Raydium CPMM', 3: 'Meteora DAMM v2', 5: 'Meteora DLMM', 4: 'Lean AMM v2', 6: 'Pump.fun' };
export const NATIVE_AMM = V2_AMM.mainnet;
export const SOL_MARGIN = 10_000_000n; // leave room for receipt rent and the transaction fee
export const MIN = { 0: L.MIN_SOL, 1: L.MIN_USDC };
/** The builds' constants for a cluster ("mainnet-beta" or "devnet"): launch.js NETS, with the notice and window as numbers. */
export const netOf = (c) => { const n = L.NETS[c === 'mainnet-beta' ? 'mainnet' : c]; return n ? { ...n, notice: Number(n.notice), window: Number(n.window) } : null; };
const b58 = (k) => (k == null ? null : typeof k === 'string' ? k : k instanceof Uint8Array ? M.b58encode(k) : k.toBase58());
/** A launch record as the pages show it: keys in base58, times as numbers, the protocol's hash in hex, the modes at
 * the top; `raw` is launch.js's decoding (with its key), which the program's formulas and builders take. */
export function view(raw) {
  const p = raw.protocol;
  // Matching a stored recipient alone does not establish program control.
  // Check the recorded seed and bump with the standard off-curve check.
  const validDestination = !!p && L.destination(p.seed,p.destBump,p.program)?.toBase58() === b58(p.destination);
  return { ...raw, ...(!p || validDestination ? {} : {invalidProtocolDestination:true}), raw, key: b58(raw.key), mint: b58(raw.mint), vault: b58(raw.vault), quoteVault: b58(raw.quoteVault), launcher: b58(raw.launcher), team: b58(raw.team), pool: b58(raw.pool), position: b58(raw.position),
    announced: Number(raw.announced), start: Number(raw.start), end: Number(raw.end), deadline: Number(raw.deadline), opened: Number(raw.opened),
    mintMode: raw.mintMode ?? p?.mintMode ?? 0, protocol: p ? { program: b58(p.program), hash: M.hex(p.hash), destination: b58(p.destination), seed: p.seed, destBump: p.destBump } : null,
    terms: { ...raw.terms, lpDest: b58(raw.terms.lpDest), config: b58(raw.terms.config) }, lpKey: b58(raw.lpKey),
    // the LP goes to the pinned protocol (unlocked or with its fee rights)
    lpToProtocol: !!(validDestination && raw.terms.lpDest && b58(raw.terms.lpDest) === b58(p.destination)) };
}
/** Is a launch that stops at its hard cap full? What a contribution of `amount` would take. */
export const full = (l) => L.full(l.raw);
export const takes = (l, amount) => L.takes(l.raw, amount);
export const decode = (data, address) => { const raw = L.decodeLaunch(data, address); return raw && view(raw); };
export const phase = (l, now) => L.phase(l.scheduled && !l.raw.scheduled ? { ...l.raw, scheduled:true } : l.raw, now);
export const refundable = (l, now) => L.refundable(l.raw, now);
/** What a receipt of `amount` gets, if the launch had `raised` in (a what-if before the end): { tokens, back, total }. */
export function shareOf(l, amount, raised = l.raw.raised) {
  const r = BigInt(raised) === l.raw.raised ? l.raw : { ...l.raw, raised: BigInt(raised) };
  return { ...L.shares(r, amount), total: L.usedOf(r) };
}
/** What Finalize does with the raise (a preview before it): { used, fee, treasury, buyback, pool, protocol }. */
export function split(l) {
  const used = L.usedOf(l.raw);
  return { used, fee: L.fee(used), treasury: L.treasuryCut(used), buyback: L.buybackCut(used), pool: L.poolQuote(l.raw, used), protocol: L.protocolQuote(l.raw, used) };
}
export const vested = (l, now) => L.vested(l.raw, now);
export const authority = (launch, program) => M.findProgramAddress([Uint8Array.from('auth', (c) => c.charCodeAt(0)), M.key(launch)], program);
/** The protocol's destination as the program computes it at Announce: the program address of [seed, [bump]] under the
 * protocol program, without the off-curve test (launch.js `destination` answers null where the curve test fails). */
export const destination = (seed, bump, program) => M.b58encode(M.sha256(Uint8Array.from([...seed, bump, ...M.key(program), ...new TextEncoder().encode('ProgramDerivedAddress')])));
/** The table's amounts for a supply, the team's and the protocol's tokens and the pool's share `bps`: the contributors'
 * tokens are the most for which presale + ⌊presale·bps/10000⌋ fits, the pool's follow. What does not divide (at most
 * one base unit) goes to the team if it has a share, else to the protocol if it has one; else that unit is burned
 * from the launcher's account in the Announce transaction (`burn`), so that the table is the whole supply. Never to a
 * 0% team. → { presale, pool, team, protocol, burn, supply } or null if it cannot be made. */
export function solveTable(supply, team, protocol, bps, contributorBps = null) {
  if (contributorBps !== null) return L.splitTable(supply, team, protocol, contributorBps);
  const S = BigInt(supply), T = BigInt(team), P = BigInt(protocol), B = BigInt(bps), R = S - T - P;
  if (R <= 0n || B <= 0n) return null;
  let p = (R * 10000n) / (10000n + B);
  while (p > 0n && p + (p * B) / 10000n > R) p--;
  while (p + 1n + ((p + 1n) * B) / 10000n <= R) p++;
  const pool = (p * B) / 10000n, left = R - p - pool;
  if (!(p > 0n && pool > 0n)) return null;
  return T ? { presale: p, pool, team: T + left, protocol: P, burn: 0n, supply: S } : P ? { presale: p, pool, team: 0n, protocol: P + left, burn: 0n, supply: S }
    : { presale: p, pool, team: 0n, protocol: 0n, burn: left, supply: S - left };
}
/** Validate the actual pool deposit at the minimum possible successful
 * raise. Fee schedules and the mint must be read again before Announce. */
export function openingIssue(pool, fees, transferFee, epoch, soft, bps, protocol, quoteInfo) {
  const net = netAmount(pool, transferFee, epoch);
  if (!net) return 'The transfer tax leaves no tokens for the pool.';
  if (fees && soft && bps) {
    const quote = quoteNet({quoteInfo},L.poolQuote({protocol,poolBps:BigInt(bps)},soft));
    if (!quote) return 'The raise token fee leaves no quote tokens for the pool.';
    if ((net + fees.virtualA) * (quote + fees.virtualB) < 1000000n)
      return 'The opening pool would have too little liquidity at the soft cap. Increase its token allocation or raise the minimum.';
  }
  return null;
}
export const receiptWarning = 'At the hard cap, this receipt could round down to zero tokens. Higher demand or a transfer tax can reduce the claim further.';
export const roundsToZero = (l, amount) => amount > 0n && l.tPresale * amount < (l.raised > l.hard ? l.raised : l.hard);

/** The team recipient Announce records when the team has no share: the System program's address (no one can hold a
 * token account for it; nothing is ever paid). lean-launch INTERFACE.md §4.1 allows it, or the launcher. */
export const NO_TEAM = M.SYSTEM;
/** Does this cluster's build take USDC launches? (launch.js NETS: the mainnet builds do not.) */
export const usdcOn = (cluster) => netOf(cluster)?.usdcLaunches !== false;
/** A Burn of `amount` from `account` (its owner signs), before Announce. */
export const burn = ({ tokenProgram, account, mint, owner, amount }) => ({ programId: tokenProgram, keys: [{ pubkey: account, isSigner: false, isWritable: true }, { pubkey: mint, isSigner: false, isWritable: true }, { pubkey: owner, isSigner: true, isWritable: false }],
  data: Uint8Array.from([8, ...new Uint8Array(new BigUint64Array([BigInt(amount)]).buffer)]) });
/** SetAuthority of a mint (`kind` 0 mint tokens, 1 freeze account) to `to` (null: none), signed by its holder. */
export const setAuthority = ({ tokenProgram, mint, holder, kind, to = null }) => ({ programId: tokenProgram, keys: [{ pubkey: mint, isSigner: false, isWritable: true }, { pubkey: holder, isSigner: true, isWritable: false }],
  data: Uint8Array.from([6, kind, ...(to ? [1, ...M.key(to)] : [0])]) });

// ---------------------------------------------------------------- the pins and the reads

/** The launch programs pinned for a cluster (config.js `launches[cluster]`: { amm, cpmm, damm }, each { program,
 * build } or null) → { cluster, programs: [{ program, venue, build }], usdc, notice, window }; programs empty: none
 * deployed there. */
export function pinnedLaunches(pins, cluster) {
  const p = pins?.[cluster] || {}, alt = M.isKey(p.alt) ? p.alt : L.ALTS[cluster === 'mainnet-beta' ? 'mainnet' : cluster] || null;
  const programs = [];
  // Separate v5 and capped builds can serve the same venue. No inferred or user-supplied
  // program IDs, and no capped builder without an independently pinned executable.
  const families = cluster === 'mainnet-beta' && p.scheduled ? [p, p.scheduled] : [p];
  for (const group of families) for (const walletCaps of [false, true]) {
    const scheduled = group !== p;
    for (const [name, venue] of Object.entries(VENUE_KEYS)) {
      if (venue === AMM_V2 && !scheduled) continue;
      if (venue === DLMM && (!scheduled || walletCaps)) continue;
      const a = (walletCaps ? group.capped : group)?.[name];
      const configurableFees = name === 'ammV2Fees';
      if (configurableFees && a && (!M.isKey(a.program) || !isV2FeeBuild('mainnet',{...a,walletCaps})))
        fail('Unrecognized native Fair Launch fee build. Check deployment pins.');
      if (a?.configurableFees != null && a.configurableFees !== configurableFees)
        fail('Fair Launch release and fee capability disagree.');
      if (!M.isKey(a?.program)) continue;
      const published = /^[0-9a-f]{64}$/.test(a.build || '') && Number.isSafeInteger(a.size) && a.size > 0;
      if ((walletCaps || scheduled) && !published) continue;
      if (programs.some((q) => q.program === a.program)) fail('Duplicate Fair Launch program in the site configuration.');
      programs.push({ program: a.program, venue, ...(scheduled ? { scheduled:true } : {}), ...(walletCaps ? { walletCaps: true } : {}),
        ...(configurableFees ? {configurableFees:true} : {}), build: published ? a.build : null, size: published ? a.size : null });
    }
  }
  // An optional wallet limit is encoded in Announce. A single verified
  // split program per venue handles both receipt layouts.
  if (cluster === 'mainnet-beta') for (const family of ['split','instant','quote','extendedQuote']) {
    const extendedQuote=family==='extendedQuote', customQuote = extendedQuote || family === 'quote', instant = family === 'instant' || customQuote;
    for (const [name, a] of Object.entries(p.scheduled?.[family] ?? {})) {
      const venue = VENUE_KEYS[name], expected = (extendedQuote ? extendedQuoteBuilds : customQuote ? quoteBuilds : instant ? instantBuilds : splitBuilds)[venue];
      if (!['ammV2Fees','cpmm','damm','dlmm'].includes(name) || !expected || !expected[0] || !M.isKey(a?.program) ||
          a.size !== expected[0] || a.build !== expected[1] || programs.some(q => q.program === a.program))
        fail('Invalid custom token split program or build.');
      programs.push({ program:a.program, venue, scheduled:true, customSplit:true, size:a.size, build:a.build,
        ...(extendedQuote ? {extendedQuote:true} : {}), ...(customQuote ? {customQuote:true} : {}), ...(instant ? {instant:true} : {}), ...(venue === AMM_V2 ? {configurableFees:true} : {}) });
    }
  }
  if(cluster==='mainnet-beta' && pumpBuild && p.pump===true) {
    if(!M.isKey(pumpBuild.program) || !/^[a-f0-9]{64}$/.test(pumpBuild.build) ||
       !Number.isSafeInteger(pumpBuild.size) || pumpBuild.size<=0 || programs.some(p=>p.program===pumpBuild.program))
      fail('Invalid Pump.fun release.');
    programs.push({...pumpBuild,venue:PUMP,scheduled:true,instant:true});
  }
  // Keep the native selection even when the RPC filters out a missing
  // deployment. A partial configuration cannot authorize a v1 fallback.
  const custom = programs.some(p => p.configurableFees);
  const native = cluster === 'mainnet-beta' && !!(custom || p.scheduled?.ammV2 || p.scheduled?.capped?.ammV2);
  return { ...(netOf(cluster) || {}), cluster, programs, alt, ...(native ? {native:true} : {}), ...(custom ? {custom:true} : {}) };
}
export const capProgram = (pin, venue) => pin?.programs?.find((p) => p.venue === venue && !p.scheduled && p.walletCaps === true &&
  M.isKey(p.program) && /^[a-f0-9]{64}$/.test(p.build || '') && Number.isSafeInteger(p.size) && p.size > 0) || null;
// New programs have their own release pins. Legacy sales keep their original
// settlement time, even when the two releases use identical account layouts.
const validScheduled = p => p?.scheduled === true && M.isKey(p.program) &&
  /^[a-f0-9]{64}$/.test(p.build || '') && Number.isSafeInteger(p.size) && p.size > 0;
export function scheduledProgram(pin, venue, limited = false, customSplit = false, instant = false, customQuote = false, extendedQuote = false) {
  if (customQuote || instant || customSplit) {
    const expected=(extendedQuote ? extendedQuoteBuilds : customQuote ? quoteBuilds : instant ? instantBuilds : splitBuilds)[venue];
    return pin?.cluster === 'mainnet-beta' && expected && pin.programs?.find(p => validScheduled(p) &&
      p.venue === venue && p.customSplit === true && !!p.extendedQuote === extendedQuote && !!p.customQuote === customQuote && !!p.instant === (instant || customQuote) && p.size === expected[0] &&
      p.build === expected[1] && !!p.configurableFees === (venue === AMM_V2)) || null;
  }
  // Keep the release choice through RPC filtering, even if both new
  // programs are unavailable. Never downgrade a creator's transaction.
  const custom = venue === AMM_V2 && (pin?.custom || pin?.programs?.some(p=>p.configurableFees));
  return pin?.cluster === 'mainnet-beta' && pin.programs?.find(p => validScheduled(p) &&
    !p.customSplit && p.venue === venue && (venue === DLMM || !!p.walletCaps === !!limited) && !!p.configurableFees === !!custom) || null;
}
export function creationVenues(pin) {
  const native = pin?.cluster === 'mainnet-beta' && (pin.native || pin.programs.some(p => p.venue === AMM_V2 && p.scheduled));
  const list = native ? [AMM_V2, CPMM, DAMM] : [CPMM, DAMM, AMM];
  if (scheduledProgram(pin,DLMM) || scheduledProgram(pin,DLMM,false,true) || scheduledProgram(pin,DLMM,false,false,true) || scheduledProgram(pin,DLMM,false,false,true,true)) list.push(DLMM);
  return list;
}
export function nativeRelease(pin, program) {
  const p = pin?.programs?.find(p => p.program === program);
  if (pin?.cluster !== 'mainnet-beta' || !validScheduled(p) || p.venue !== AMM_V2 ||
      !!p.configurableFees !== isV2FeeBuild('mainnet',p))
    fail('Unsupported settlement venue or wallet limit for this native Fair Launch release.');
  return {cluster:'mainnet', program, walletCaps:!!p.walletCaps, ...(p.extendedQuote ? {extendedQuote:true} : {}), ...(p.customQuote ? {customQuote:true} : {}), ...(p.instant ? {instant:true} : {}), ...(p.customSplit ? {customSplit:true} : {}), ...(p.configurableFees ? {configurableFees:true} : {})};
}
// The AMM may be upgraded. Recheck its complete allocation with the frozen
// Launch program at every funding action, independently of the gate cache.
// Withdrawals and refunds must not depend on the AMM still being available.
export async function verifyNative({read, pin, program, quote = SOL}) {
  const release = nativeRelease(pin, program);
  await gate({read, pin, program, quote});
  if (!read.genesisHash || !read.finalized) fail('A finalized network read is required for Lean AMM v2.');
  const [genesisHash, [clock, executable, programData, amm, data]] = await Promise.all([
    read.genesisHash(), read.finalized([CLOCK, program, String(L.programData(program)), NATIVE_AMM, String(L.programData(NATIVE_AMM))])
  ]);
  if (clock?.owner !== 'Sysvar1111111111111111111111111111111111111' || clock.data?.length !== 40 ||
      Math.abs(clockTime(clock) - Math.floor(Date.now()/1000)) > 90)
    fail('The finalized network clock is unavailable or stale.');
  const slot = Number(new DataView(Uint8Array.from(clock.data).buffer).getBigUint64(0, true));
  return verifyV2({...release, slot, genesisHash, launch:{program,executable,programData},
    venue:{program:NATIVE_AMM, executable:amm, programData:data}});
}
export const walletReceipt = (launch, wallet, program) => M.b58encode(M.sha256(Uint8Array.from([
  ...M.key(wallet), ...new TextEncoder().encode(L.walletSeed(launch)), ...M.key(program)
])));
export const previewDeposit = (l, requested, walletTotal = 0n)  => {
  const gross=BigInt(requested);
  if(!l.extendedQuote || gross<0n || gross>=1n<<64n)return L.contribution(l.raw ?? l,gross,walletTotal);
  const net=quoteNet(l,gross);
  const preview=L.contribution(l.raw ?? l,net,walletTotal);
  if(!preview.error && preview.accepted!==net)return {...preview,error:21,accepted:0n};
  return {...preview,gross,transferFee:gross-net};
};
const LOADERS = [LOADER_UPG, LOADER_V2, 'LoaderV411111111111111111111111111111111111'];
/** The pin with only the programs that are on chain (an account of a loader at the pinned id): a program pinned
 * before it is deployed is not used, and the pages say "not deployed yet". */
export async function deployed({ read, pin }) {
  const got = await read(pin.programs.map((p) => p.program));
  return { ...pin, programs: pin.programs.filter((_, i) => got[i] && LOADERS.includes(got[i].owner)) };
}
/** Every cluster with a pinned launch program, mainnet first. */
export const launchClusters = (pins) => Object.keys(pins || {}).map((c) => pinnedLaunches(pins, c)).filter((k) => k.programs.length).sort((a, b) => (b.cluster === 'mainnet-beta') - (a.cluster === 'mainnet-beta'));
const needPin = (pin) => (pin?.programs?.length ? pin : fail('no launch program is pinned for this cluster: nothing can be sent'));
const tokenOf = (acc, tokenProgram) => (acc && acc.owner === tokenProgram ? F.decodeTokenAccount(acc.data) : null);
/** The Clock sysvar's unix time (i64 at 32), or null. */
export const clockTime = (acc) => (acc && acc.data.length >= 40 ? Number(new DataView(Uint8Array.from(acc.data).buffer).getBigInt64(32, true)) : null);

/** Token-2022 token metadata. Keep each string within its own TLV, and read the URI
 * separately from the bounded name and symbol. A missing URI still permits initials. */
export function selfName(data, mint = null) {
  const d = Uint8Array.from(data || []);
  if (d.length <= 166 || d[165] !== 1) return null;
  const v = new DataView(d.buffer);
  for (let o = 166; o + 4 <= d.length;) {
    const type = v.getUint16(o, true), len = v.getUint16(o + 2, true), end = o + 4 + len;
    if (!type || end > d.length) break;
    if (type === 19 && len >= 72) {
      if (mint && M.b58encode(d.slice(o + 36, o + 68)) !== b58(mint)) return null;
      const str = (at, max) => {
        if (at + 4 > end) throw Error();
        const n = v.getUint32(at, true);
        if (at + 4 + n > end) throw Error();
        const s = new TextDecoder().decode(d.slice(at + 4, at + 4 + Math.min(n, max))).replace(/\0+$/, '').trim();
        return [s, at + 4 + n];
      };
      try {
        const [name, a] = str(o + 68, 128), [symbol, b] = str(a, 48);
        const uri = b + 4 <= end && v.getUint32(b, true) <= 2048 ? str(b, 2048)[0] : '';
        return { name: name.slice(0, 64), symbol: symbol.slice(0, 16), ...(uri ? { uri } : {}) };
      } catch { return null; }
    }
    o = end;
  }
  return null;
}

/** A launch as read directly: { address, program, venue, l (view), lamports, auth, now, mint, vault, quoteVault, wallet,
 * receipts }. `wallet`: its associated accounts and its receipts among `receipts` (addresses from a scan or this
 * browser's memory; only those that are, on chain, the program's receipts of this launch and this wallet are kept).
 * `now`: the cluster's clock (the Clock sysvar), or this computer's if the sysvar was not read. */
export async function readLaunch({ read, pin, address, wallet = null, receipts = [], receiptsFor = null }) {
  const [r] = await readLaunches({ read, pin, addresses: [address] });
  if (r.error) fail(r.error);
  const l = r.l, usdc = r.usdc;
  const canonical = wallet && l.walletCap ? walletReceipt(address, wallet, r.program) : null;
  // The verified owner determines the single program to scan. A capped
  // receipt is deterministic, so those sales require no index lookup.
  const scanned = !canonical && wallet && receiptsFor ? await receiptsFor(r.program) : [];
  const keep = canonical ? [canonical] : [...new Set([...receipts,...scanned].filter(M.isKey))];
  let w = null, found = [];
  if (wallet) {
    const tokenAta = M.ataAddress(wallet, l.mint, r.mint.tokenProgram), usdcAta = usdc ? M.ataAddress(wallet, usdc, l.quoteTokenProgram||M.TOKEN) : null;
    const [wa, ta, ua, ...rs] = await read([wallet, tokenAta, usdcAta || M.SYSTEM, ...keep]);
    w = { lamports: wa ? BigInt(wa.lamports) : 0n, tokenAta, usdcAta, token: tokenOf(ta, r.mint.tokenProgram)?.amount ?? null, usdc: usdc ? tokenOf(ua, l.quoteTokenProgram||M.TOKEN)?.amount ?? null : null };
    if(l.customQuote && ua) {
      const balance=tokenOf(ua,l.quoteTokenProgram);
      if(!L.validQuoteAccount(ua,l.quoteTokenProgram,l) || balance?.owner!==wallet || balance?.mint!==l.quoteMint){
        w.usdc=null;
        w.quoteProblem="This wallet’s raise token account is frozen or has an incompatible owner, mint or extension.";
      }
    }
    found = keep.map((k, i) => ({ address: k, a: rs[i] })).filter((x) => x.a && x.a.owner === r.program).map((x) => ({ address: x.address, r: L.decodeReceipt(x.a.data), lamports: BigInt(x.a.lamports) }))
      .filter((x) => x.r && x.r.launch.toBase58() === address && x.r.contributor.toBase58() === wallet);
    if (canonical) {
      // Include the derived account even if a getProgramAccounts scan is missing or stale.
      const a = rs[0];
      w.receipt = canonical;
      w.receiptFunding = BigInt(a?.lamports ?? 0);
      w.receiptSetup = !a || (a.owner === M.SYSTEM && !a.executable && a.data?.length === 0);
      if (!w.receiptSetup && !found.length && !(a.owner === r.program && !a.executable &&
          a.data?.length === L.RECEIPT_SIZE && a.data.every((b) => b === 0))) {
        fail('The contribution account does not match this wallet and sale. Refresh before continuing.');
      }
    }
  }
  return { ...r, wallet: w, receipts: found };
}
const readMany = async (read, keys) => { const out = []; for (let i = 0; i < keys.length; i += 100) out.push(...(await read(keys.slice(i, i + 100)))); return out; };
/** Several launches in two reads (the records, then their mints and vaults), each checked as readLaunch checks it:
 * [{ address, program, venue, l, lamports, auth, now, mint, vault, quoteVault, usdc } | { address, error }]. */
export async function readLaunches({ read, pin, addresses }) {
  needPin(pin);
  for (const a of addresses) if (!M.isKey(a)) fail('not an address');
  const [ck, ...las] = await readMany(read, [CLOCK, ...addresses]), t = clockTime(ck), now = t ?? Math.floor(Date.now() / 1000);
  const base = addresses.map((address, i) => {
    const la = las[i];
    try {
      if (!la) fail('there is no account at this address');
      const prog = pin.programs.find((p) => p.program === la.owner);
      if (!prog) fail(`the account belongs to ${la.owner}, not to a launch program pinned for this cluster`);
      const l = decode(la.data, address);
      if (!l) fail('the account is not an announced launch of the pinned program');
      if (prog.scheduled) {
        l.raw.scheduled = l.scheduled = true;
        if (t == null) fail('The chain clock is unavailable. Refresh to check the launch date.');
        if (prog.customQuote ? l.quote !== USDC : l.quote !== SOL && l.quote !== USDC || l.quoteDecimals !== (l.quote === USDC ? 6 : 9))
          fail('The launch currency or decimals do not match the program.');
      } else if (pin.cluster === 'mainnet-beta' && l.quote !== SOL) fail('Unexpected quote currency for a legacy sale.');
      if (prog.customSplit) {
        if (scheduledProgram(pin,prog.venue,false,true,!!prog.instant,!!prog.customQuote,!!prog.extendedQuote)?.program !== la.owner)
          fail('Unrecognized custom token split program.');
        if (prog.extendedQuote) l.raw.extendedQuote=l.extendedQuote=true;
        if (prog.customQuote) l.raw.customQuote = l.customQuote = true;
        if (prog.instant) {
          if (!L.validInstantWindow(l.announced,l.start,l.end) || l.deadline !== l.end + pin.window)
            fail('Invalid Fair Launch duration or deadline.');
          l.raw.instant = l.instant = true;
        }
        // The record carries amounts, not the creator's choice of Auto vs Custom.
        l.raw.customSplit = l.customSplit = !prog.instant || l.tPool !== l.tPresale * l.poolBps / 10000n;
      }
      if ((!prog.customSplit && prog.venue !== DLMM && prog.venue !== PUMP && Boolean(l.walletCap) !== (prog.walletCaps === true)) ||
          (!l.walletCapBps && l.walletCap && (l.walletCap < (prog.customQuote ? 1n : MIN[l.quote]) || l.walletCap > l.hard))) {
        fail('The wallet limit does not match the pinned Fair Launch program.');
      }
      if (prog.venue === AMM_V2) {
        nativeRelease(pin, prog.program);
        L.checkV2Sale(l.raw, prog.configurableFees === true);
        if (l.soft < (prog.customQuote ? 1n : MIN[l.quote]) || ![0,1].includes(l.terms.lpLock) || !l.terms.lpDest || L.checkPoolTerms(AMM_V2, l.terms)) fail('Invalid native Fair Launch terms.');
      } else if (prog.venue === PUMP) {
        if(pumpProgram(pin)!==prog.program || !l.pump || l.quote!==SOL ||
           !L.validInstantWindow(l.announced,l.start,l.end) || l.deadline!==l.end+172800)
          fail('Unrecognized Pump.fun sale.');
        const a=pumpAddresses(address,prog.program);
        if(String(a.mint)!==l.mint || String(a.vault)!==l.vault || a.bump!==l.bump ||
          String(a.auth)!==l.pump.auth || a.mintBump!==l.pump.mintBump ||
          (l.state===L.FINALIZED && String(a.curve)!==l.pool))fail('Invalid Pump.fun sale addresses.');
      } else if (prog.venue === DLMM) {
        if (!validScheduled(prog) || L.checkPoolTerms(DLMM,l.terms)) fail('Invalid DLMM terms.');
      } else if (![AMM, CPMM, DAMM].includes(prog.venue)) fail('Unsupported settlement venue. No transaction can be prepared.');
      if (l.venue !== prog.venue) fail('the launch names another venue than the build of its program calls');
      const auth = M.createProgramAddress([Uint8Array.from('auth', (c) => c.charCodeAt(0)), M.key(address), [l.bump]], la.owner);
      return { address, program: la.owner, venue: prog.venue, build: prog.build, l, lamports: BigInt(la.lamports), auth, now, chainClock: t != null, usdc: l.quote === USDC ? pin.usdc : null };
    } catch (e) { return { address, error: e.message }; }
  });
  const ok = base.filter((b) => !b.error), more = await readMany(read, ok.flatMap((b) => [b.l.mint, b.l.vault, b.l.quoteVault || M.SYSTEM]));
  ok.forEach((b, i) => {
    const [ma, va, qa] = more.slice(3 * i, 3 * i + 3), mint = mintOf(b.l.mint, ma), vault = mint.program && tokenOf(va, mint.tokenProgram);
    if (b.l.pump && b.l.state===L.ANNOUNCED) {
      // Pump creates the mint and contributor vault at settlement. A sale
      // can still be refunded if creation or the external program fails.
      b.mint={address:b.l.mint,tokenProgram:M.TOKEN_2022,program:'2022',decimals:6,pending:true,supply:0n};
      b.vault=null;
      b.quoteVault=null;
      b.name={name:b.l.pump.name,symbol:b.l.pump.symbol,uri:b.l.pump.uri};
      return;
    }
    if (!mint.program) b.error = 'the launch\'s mint is not a token mint';
    else if (!vault || vault.owner !== b.auth || vault.mint !== b.l.mint) b.error = 'the launch\'s vault is not a token account of the launch\'s authority for its mint';
    else if (b.l.customQuote) {
      try {
        const bound=L.bindQuote(b.l.raw,qa,b.program,{allowFrozenFinalized:true,extendedQuote:!!b.l.extendedQuote});
        b.l.raw=bound;
        b.usdc=b.l.quoteMint=String(bound.quoteMint);
        b.l.quoteTokenProgram=String(bound.quoteTokenProgram ?? M.TOKEN);
        b.quoteVault=tokenOf(qa,b.l.quoteTokenProgram);
        if(!b.quoteVault || b.l.soft<L.quoteSoftMinimum(bound) ||
          (b.l.walletCap && !b.l.walletCapBps && b.l.walletCap<L.quoteMinimum(bound))) throw Error();
      } catch { b.error="The sale's SPL raise account or token amounts are invalid."; }
    }
    else if (b.usdc) { const q = tokenOf(qa, M.TOKEN); if (!q || q.owner !== b.auth || q.mint !== b.usdc) b.error = 'the launch\'s quote vault is not a USDC account of its authority'; else b.quoteVault = q; }
    Object.assign(b, { mint, mintData: ma?.data, vault, quoteVault: b.quoteVault ?? null });
    if (!b.error && b.l.customToken) {
      try {
        b.creatorMint = inspectCreatorMint(Uint8Array.from(ma.data));
        b.epoch = Buffer.from(ck.data).readBigUInt64LE(16);
      } catch { b.error = 'Missing or malformed custom mint or epoch.'; }
    }
  });
  // Only the extended release needs to price both legs of the receipt.
  // Recheck mutable controls from the mint alongside the bank clock.
  const extended=ok.filter(b=>!b.error && b.l.extendedQuote);
  const assets=await readMany(read,extended.map(b=>b.l.quoteMint));
  extended.forEach((b,i)=>{
    try{
      const info=inspectQuote(b.l.quoteMint,assets[i],ck,true);
      if(info.decimals!==b.l.quoteDecimals || info.quoteTokenProgram!==b.l.quoteTokenProgram)throw Error();
      b.l.quoteInfo=b.quoteInfo=info;
      b.l.quoteFingerprint=JSON.stringify(quotePolicy(info));
    }catch{b.error="The recorded Token-2022 raise mint or fee terms could not be verified.";}
  });
  return base.map((b) => (b.error ? { address: b.address, error: b.error } : b));
}

/** The terms the page showed, against the read: a difference builds nothing. */
export function compare(r, shown) {
  if (!shown) return;
  const d = [];
  for (const k of ['mint', 'quote', 'quoteMint', 'quoteDecimals', 'quoteTokenProgram', 'quoteFingerprint', 'venue', 'start', 'end', 'deadline', 'soft', 'hard', 'walletCapBps', 'projectRef', 'tPresale', 'tPool', 'tTeam', 'poolBps', 'team', 'launcher']) if (shown[k] !== undefined && String(shown[k]) !== String(r.l[k])) d.push(k==="quoteFingerprint" ? "The raise token controls changed. Refresh to review the fee and hook." : `${k}: the page showed ${shown[k]}, the chain has ${r.l[k]}`);
  // Compare the policy on percentage sales, not a stale snapshot of the
  // growing allowance. The submitted amount is checked on fresh balances.
  if (r.l.pump && shown.terms && shown.terms.fill!==r.l.terms.fill)
    d.push('The Pump.fun fill policy changed.');
  if (r.l.pump && shown.pump && (!samePump(r.l.pump,shown.pump) ||
      ['uri','name','symbol'].some(k=>r.l.pump[k]!==shown.pump[k])))d.push('The Pump.fun launch terms changed.');
  if (shown.walletCap !== undefined && (!r.l.walletCapBps || shown.walletCapBps === undefined) &&
      String(shown.walletCap) !== String(r.l.walletCap)) d.push('the wallet limit differs');
  if (shown.protocol !== undefined && (shown.protocol?.program ?? null) !== (r.l.protocol?.program ?? null)) d.push('the protocol differs');
  if (r.l.venue === DLMM && shown.terms &&
      ['binStep','baseFeeBps','lpLock','lpDest','fill'].some(k => shown.terms[k] !== r.l.terms[k]))
    d.push('the DLMM fee, bin spacing, fill policy or position rights differ');
  if (r.l.venue === AMM_V2) {
    if ((shown.mintMode !== undefined && shown.mintMode !== r.l.mintMode) ||
        (shown.customToken !== undefined && shown.customToken !== r.l.customToken)) d.push('the token policy differs');
    if (shown.terms && !Buffer.from(L.encodeTerms(shown.terms)).equals(Buffer.from(L.encodeTerms(r.l.terms))))
      d.push('the pool, fees or LP recipient differ');
  }
  if (d.length) fail(`This launch is not what the page showed; nothing was sent. ${d.join('; ')}`);
}
const receiptOf = (r, receipt) => r.receipts.find((x) => x.address === receipt) || fail('That receipt is not, on chain, this wallet\'s receipt of this launch.');
/** The wallet's own associated account, made if it is not there (the wallet pays its rent): never anyone else's. */
const ownAta = (payer, owner, mint, tokenProgram, exists, what) => (exists ? [] : owner === payer ? [M.createAta({ payer, owner, mint, tokenProgram })]
  : fail(`${what} goes to a token account of ${owner}, which has none. Only that wallet makes one from here (it pays that account's rent and owns it).`));
const base = (r, wallet) => ({ program: r.program, L: r.l.raw, contributor: wallet, contributorUsdc: r.wallet?.usdcAta, usdc: r.usdc });

/** Contribute after checking the current receipt and the cluster's clock. A capped sale always
 * reuses the deterministic account. V5 keeps its signer-based receipt creation. */
export async function contributeTx({ read, pin, address, wallet, amount, receipt = null, existing = null, shown = null }) {
  const r = await readLaunch({ read, pin, address, wallet, receipts: existing ? [existing] : [] });
  await (r.l.venue === AMM_V2 ? verifyNative : gate)({ read, pin, program: r.program, quote:r.l.quote });
  compare(r, shown);
  if(r.l.customQuote){
    if(r.wallet.quoteProblem)fail(r.wallet.quoteProblem);
    const info=r.quoteInfo || await readQuote(read,r.l.quoteMint);
    r.quoteInfo=info;
    if(info.decimals!==r.l.quoteDecimals || info.quoteTokenProgram!==r.l.quoteTokenProgram)
      fail("The recorded raise mint or decimals changed. Nothing was sent.");
    await checkQuoteFees(read,r.l,true);
  }
  if (r.l.venue===PUMP && !samePump(r.l.pump,await readPump({read,pin})))
    fail('The Pump.fun settings changed. No contribution was prepared.');
  if (r.l.venue === DLMM) await checkDlmmRelease(read);
  if (L.full(r.l.raw)) fail('This Fair Launch has reached its maximum and takes no more.');
  if (phase(r.l, r.now) !== 'open') fail('The Fair Launch window is not open on chain.');
  if (r.l.paidBack !== 0n) fail('This launch has paid something back: it takes no more contributions.');
  const amt = BigInt(amount), capped = !!r.l.walletCap;
  const canonical = r.wallet.receipt;
  if (capped && ((existing && existing !== canonical) || (receipt && receipt !== canonical))) {
    fail('Use the single receipt for this wallet and sale.');
  }
  const target = capped ? canonical : existing || receipt;
  const old = capped ? r.receipts[0] : existing ? receiptOf(r, existing) : null;
  const preview = previewDeposit(r.l, amt, old?.r.amount ?? 0n);
  if(r.l.extendedQuote && preview.error===21)fail("Enter an amount that fits the remaining hard cap after transfer fees.");
  if(r.l.extendedQuote && preview.error===3 && preview.transferFee===amt)fail("This deposit would be entirely consumed by the raise token’s transfer fee.");
  if (preview.error === 8 && r.l.walletCapBps) {
    const min = L.effectiveMinimum(r.l);
    fail(`The minimum is ${min} ${r.l.quote ? quoteLabel(r.l)+' base units' : 'lamports'}. A smaller amount must fill your remaining allowance exactly.`);
  }
  if (preview.error === 8) fail(`One contribution is at least ${r.l.customQuote ? L.quoteMinimum(r.l)+' base units of '+quoteLabel(r.l) : r.l.quote ? '1 USDC' : '0.01 SOL'}.${capped ? ' A smaller amount must fill your remaining allowance exactly.' : ''}`);
  if (preview.error) fail(L.ERRORS[preview.error]);
  if (!M.isKey(target)) fail('no receipt account');
  if (r.l.quote === SOL ? r.wallet.lamports < preview.accepted + SOL_MARGIN : (r.wallet.usdc ?? 0n) < (r.l.extendedQuote ? amt : preview.accepted)) fail(r.l.quote === SOL ? 'This wallet does not hold that much SOL (and a little for fees and the receipt\'s rent).' : 'This wallet\'s raise token account does not hold that much.');
  let setup = [], receiptDeposit = 0n;
  if (capped && r.wallet.receiptSetup) {
    const rent = await rentOf(read, L.RECEIPT_SIZE);
    receiptDeposit = rent > r.wallet.receiptFunding ? rent - r.wallet.receiptFunding : 0n;
    const prep = await L.prepareWalletReceipt({ program: r.program, launch: address, contributor: wallet,
      rent, balance: r.wallet.receiptFunding });
    if (b58(prep.receipt) !== canonical) fail('The wallet receipt derivations disagree.');
    setup = prep.ixs;
  } else if (!capped && !existing) {
    receiptDeposit = M.rent(L.RECEIPT_SIZE);
    setup = [M.createAccount({ from: wallet, to: target, space: L.RECEIPT_SIZE, owner: r.program })];
  }
  const ix = L.contribute({ ...base(r, wallet), receipt: target, amount: amt, ...(r.l.extendedQuote?{minNet:preview.accepted}:{}),newReceipt: !capped && !existing });
  if(r.l.extendedQuote)await attachQuoteHook(ix,read,r.l,amt);
  return { ixs: [...setup, ix], read: r, amount: preview.accepted, debited:r.l.extendedQuote ? amt : preview.accepted, receipt: target, receiptDeposit, remaining: preview.remainingAfter };
}

// Pin the SDK's last mint read to the fee schedule and authorities used for
// the receipt estimate. A zero-excess claim deliberately skips that read.
async function attachQuoteHook(ix,read,l,amount){
  const checked=async keys=>{
    if(keys.length!==1 || String(keys[0])!==l.quoteMint)return read(keys);
    const [account,clock]=await read([l.quoteMint,CLOCK]);
    const info=inspectQuote(l.quoteMint,account,clock,true);
    if(JSON.stringify(quotePolicy(info))!==l.quoteFingerprint)
      fail("The raise token controls changed. Review the sale again.");
    return [account];
  };
  return addQuoteHook(ix,checked,{sale:l.raw,amount});
}

// Always look up the current hook and derive its accounts from the actual transfer.
async function outgoing(ix,read,r,destination,amount,payer) {
  const hook=r.creatorMint?.transferHook;
  if (!hook) return ix;
  const original=ix.keys.length;
  await addTokenHook(ix,read,{hook,source:r.l.vault,mint:r.l.mint,destination,authority:r.auth,amount});
  if (ix.keys.slice(original).some(k=>String(k.pubkey)===payer)) fail('A transfer hook cannot use the payer.');
  return ix;
}

/** Claim of the wallet's `receipt` after Finalize: its tokens, and the quote above the hard cap. → { ixs, read, share }. */
export async function claimTx({ read, pin, address, wallet, receipt, shown = null, approveWithheldExcess }) {
  const r = await readLaunch({ read, pin, address, wallet, receipts: [receipt] });
  await gate({ read, pin, program: r.program });
  compare(r, shown);
  if (r.l.state !== L.FINALIZED) fail('On chain this launch is not finalized.');
  const q = receiptOf(r, receipt), share = shareOf(r.l, q.r.amount), tp = r.mint.tokenProgram;
  const tokenOnly=r.l.customQuote && share.back===0n;
  if(!tokenOnly && r.wallet.quoteProblem)fail(r.wallet.quoteProblem);
  if(!tokenOnly && r.l.raw.quoteVaultFrozen)fail("The raise vault is frozen. The issuer must unfreeze it for this claim to return the excess.");
  const pre = [...ownAta(wallet, wallet, r.l.mint, tp, r.wallet.token != null, 'The claim'), ...(r.usdc && !tokenOnly ? ownAta(wallet, wallet, r.usdc, r.l.quoteTokenProgram||M.TOKEN, r.wallet.usdc != null, 'The part above the hard cap') : [])];
  const received=quoteNet(r.l,share.back);
  if(share.back && !received && !netAmount(share.tokens,r.creatorMint?.transferFee,r.epoch))fail("The current transfer fee would consume the entire excess. Your receipt stays open.");
  const acceptWithheldExcess=!!share.back && !received;
  if(acceptWithheldExcess && await approveWithheldExcess?.(share.back,r.l.quoteMint,receipt)!==true)
    fail("The issuer fee would consume all "+share.back+" base units of excess for "+r.l.quoteMint+". The receipt stays open unless the owner explicitly accepts this loss.");
  const ix=L.claim({ ...base(r, wallet), receipt, receiptAmount:q.r.amount, acceptWithheldExcess, tokenAccount: r.wallet.tokenAta, tokenProgram: tp });
  if(!r.l.extendedQuote || share.tokens)await outgoing(ix,read,r,r.wallet.tokenAta,share.tokens,wallet);
  if(r.l.extendedQuote)await attachQuoteHook(ix,read,r.l,share.back);
  return {ixs:[...pre,ix],read:r,share,received};
}

/** Refund of the wallet's `receipt`: the whole amount, once the launch is refundable by the cluster's clock. */
export async function refundTx({ read, pin, address, wallet, receipt, shown = null }) {
  const r = await readLaunch({ read, pin, address, wallet, receipts: [receipt] });
  await gate({ read, pin, program: r.program });
  compare(r, shown);
  if (!refundable(r.l, r.now)) fail('On chain this launch cannot be refunded (yet).');
  if(r.wallet.quoteProblem)fail(r.wallet.quoteProblem);
  const q = receiptOf(r, receipt);
  const ix=L.refund({ ...base(r, wallet), receipt });
  const received=quoteNet(r.l,q.r.amount);
  if(!received)fail("The current transfer fee would consume the refund. Your receipt stays open.");
  if(r.l.extendedQuote)await attachQuoteHook(ix,read,r.l,q.r.amount);
  return { ixs: [...(r.usdc ? ownAta(wallet, wallet, r.usdc, r.l.quoteTokenProgram||M.TOKEN, r.wallet.usdc != null, 'The refund') : []), ix], read: r, received, amount: q.r.amount };
}

/** TeamClaim (anyone; it pays only the team recipient fixed at Announce). → { ixs, read, due }. */
export async function teamClaimTx({ read, pin, address, wallet, shown = null }) {
  const r = await readLaunch({ read, pin, address, wallet });
  await gate({ read, pin, program: r.program });
  compare(r, shown);
  if (r.l.state !== L.FINALIZED) fail('On chain this launch is not finalized.');
  const due = vested(r.l, r.now).claimable;
  if (due <= 0n) fail('Nothing has vested since the last team claim.');
  const tp = r.mint.tokenProgram, to = M.ataAddress(r.l.team, r.l.mint, tp), [ta] = await read([to]);
  return { ixs: [...ownAta(wallet, r.l.team, r.l.mint, tp, !!tokenOf(ta, tp), 'The team\'s tokens'), await outgoing(L.teamClaim({ program: r.program, L: r.l.raw, teamToken: to, tokenProgram: tp }),read,r,to,due,wallet)], read: r, due };
}

/** Reclaim: the launcher takes the supply back, before the window opens or once the launch is refundable. */
export async function reclaimTx({ read, pin, address, wallet, shown = null }) {
  const r = await readLaunch({ read, pin, address, wallet });
  await gate({ read, pin, program: r.program });
  compare(r, shown);
  if (r.l.launcher !== wallet) fail('Only the launcher reclaims a launch\'s supply.');
  if (r.l.state !== L.ANNOUNCED || !(r.now < r.l.start || refundable(r.l, r.now))) fail('On chain the supply cannot be reclaimed now.');
  const tp = r.mint.tokenProgram;
  return { ixs: [...ownAta(wallet, wallet, r.l.mint, tp, r.wallet.token != null, 'The supply'), await outgoing(L.reclaim({ program: r.program, L: r.l.raw, launcherToken: r.wallet.tokenAta, tokenProgram: tp }),read,r,r.wallet.tokenAta,r.vault.amount,wallet)], read: r };
}

const toIx = (i) => (i instanceof TransactionInstruction ? i : new TransactionInstruction({ programId: new PublicKey(i.programId), keys: i.keys.map((k) => ({ ...k, pubkey: new PublicKey(k.pubkey) })), data: Buffer.from(i.data) }));
/** The size of a transaction of `ixs` paid by `payer`: legacy, or v0 with the lookup table `alt` (the network takes 1,232 bytes). */
export function txSize(ixs, payer, alt = null) {
  if (alt) { const m = new TransactionMessage({ payerKey: new PublicKey(payer), recentBlockhash: M.SYSTEM, instructions: ixs.map(toIx) }).compileToV0Message([alt]); return new VersionedTransaction(m).serialize().length; }
  const m = new Transaction({ feePayer: new PublicKey(payer), recentBlockhash: M.SYSTEM }).add(...ixs.map(toIx)).compileMessage();
  return m.serialize().length + 1 + 64 * m.header.numRequiredSignatures;
}
const LUT = AddressLookupTableProgram.programId.toBase58();
const netKey = (pin) => L.NETS[pin.cluster === 'mainnet-beta' ? 'mainnet' : pin.cluster];
/** The cluster's lookup table, read directly and checked as launch.js says (`altOk`: frozen, exactly the builds' fixed
 * addresses): an AddressLookupTableAccount. `address`: the pinned one, or one this browser made. */
export async function readAlt({ read, pin, address = pin.alt }) {
  if (!M.isKey(address)) fail('This cluster has no lookup table for Finalize yet.');
  const [a] = await read([address]);
  if (!a || a.owner !== LUT) fail('The lookup table is not on chain.');
  const t = new AddressLookupTableAccount({ key: new PublicKey(address), state: AddressLookupTableAccount.deserialize(Uint8Array.from(a.data)) });
  if (!L.altOk(t, netKey(pin))) fail('The lookup table is not the cluster\'s: it is not frozen, or not exactly the builds\' fixed addresses.');
  return t;
}
/** Making the cluster's lookup table: three transactions (create, extend, freeze), signed by `wallet`. → { address, txs }. */
export const altTxs = ({ pin, wallet, recentSlot }) => { const a = L.altInstructions({ authority: wallet, payer: wallet, recentSlot, net: netKey(pin) }); return { address: a.address.toBase58(), txs: [[a.create], [a.extend], [a.freeze]] }; };

/** Step 1 of a Lean AMM Finalize: open the pool (launch.js `ammPrepare`), fresh pool and LP mint keypairs signing.
 * → { ixs, signers, pool, lpMint, read }. Nobody can deposit before Finalize (the supply is in the vault), and
 * Finalize requires the pool empty, so the two transactions need not be one. */
export async function ammPrepareTx({ read, pin, address, wallet, shown = null }) {
  const r = await readLaunch({ read, pin, address, wallet });
  await gate({ read, pin, program: r.program, quote:r.l.quote });
  compare(r, shown);
  if (r.l.venue !== AMM || phase(r.l, r.now) !== 'finalize') fail('On chain this launch cannot be finalized now.');
  const pool = Keypair.generate(), lpMint = Keypair.generate();
  const { instructions } = L.ammPrepare({ program: r.program, net: netKey(pin), L: r.l.raw, payer: wallet, pool: pool.publicKey, lpMint: lpMint.publicKey, rent: (n) => Number(M.rent(n)), tokenProgram: r.mint.tokenProgram });
  if (txSize(instructions, wallet) > 1232) fail('The pool\'s transaction is over a transaction\'s size: nothing is sent.');
  return { ixs: instructions, signers: [pool, lpMint], pool: pool.publicKey.toBase58(), lpMint: lpMint.publicKey.toBase58(), read: r };
}
/** Is the Lean AMM pool of step 1 there: the pool the AMM's, the LP mint and the authority's LP account made? */
export async function ammPrepared({ read, pin, r, prep }) {
  if (!prep || !M.isKey(prep.pool) || !M.isKey(prep.lpMint)) return false;
  const [p, m, lp] = await read([prep.pool, prep.lpMint, M.ataAddress(r.auth, prep.lpMint, M.TOKEN)]);
  return !!(p && p.owner === netKey(pin).amm && m && m.owner === M.TOKEN && lp && lp.owner === M.TOKEN);
}

/** Finalize (anyone), sent as a v0 transaction with the cluster's lookup table (`alt`, from readAlt). Raydium CPMM and
 * Meteora DAMM v2 take launch.js's venue accounts; the Lean AMM the pool of step 1 (`prep`: { pool, lpMint }). With a
 * protocol, its token and USDC accounts are made first by the sender, who pays their rent. The sender lends the
 * authority launch.js LEND lamports on CPMM and DAMM v2 (what is not spent comes back in the same instruction).
 * → { ixs, signers (keypairs), read, size }. */
/** The rent-exempt minimum of `len` bytes from the cluster's Rent sysvar (lamports per byte-year × the exemption
 * threshold, over 128 + len bytes), not a constant: mainnet and devnet lowered it in 2026 (165 bytes: 754,475, not
 * 2,039,280). A wSOL account funded above it holds the excess as a balance, which Finalize refuses (error 5). */
export async function rentOf(read, len) {
  const [a] = await read(['SysvarRent111111111111111111111111111111111']);
  if (!a || a.data.length < 16) fail('The Rent sysvar could not be read.');
  const v = new DataView(Uint8Array.from(a.data).buffer);
  return BigInt(Math.floor((128 + len) * Number(v.getBigUint64(0, true)) * v.getFloat64(8, true)));
}
export async function finalizeTx({ read, pin, address, wallet, alt, prep = null, shown = null }) {
  const r = await readLaunch({ read, pin, address, wallet });
  if (r.l.venue===PUMP) fail('Use pumpFinalize to settle a Pump.fun launch.');
  await gate({ read, pin, program: r.program, quote:r.l.quote });
  compare(r, shown);
  const l = r.l, raw = l.raw, net = l.scheduled ? scheduledNet(l.quoteMint) : netKey(pin), tp = r.mint.tokenProgram;
  if (phase(l, r.now) !== 'finalize') fail('On chain this launch cannot be finalized now.');
  if (l.venue === AMM_V2) fail('Use the two-step Lean AMM v2 settlement with persistent signer recovery.');
  if (!alt) fail('Finalize is sent with the cluster\'s lookup table, which this page has not read.');
  const lend = l.venue === AMM ? 0n : l.venue === DLMM ? 150_000_000n : BigInt(net.lend ?? L.LEND);
  if (l.venue === DLMM) await checkDlmmRelease(read);
  if (l.venue === DLMM && r.wallet.lamports < 400_000_000n)
    fail('Allow 0.4 SOL for DLMM account rent and transaction fees. The unspent rent advance returns in this transaction.');
  if (r.wallet.lamports < lend + 60_000_000n) fail(`Finalize lends the venue ${Number(lend) / 1e9} SOL for its rent and pool fee (what is not spent comes back in the same instruction): this wallet needs about ${Number(lend + 60_000_000n) / 1e9} SOL.`);
  const quoteMint = l.quote ? r.usdc : M.NATIVE_MINT, signers = [], spare = () => Keypair.generate().publicKey.toBase58();
  let venue;
  if (l.venue === AMM) {
    if (!(await ammPrepared({ read, pin, r, prep }))) fail('Open the pool first (step 1).');
    venue = L.ammPrepare({ program: r.program, net, L: raw, payer: wallet, pool: prep.pool, lpMint: prep.lpMint, rent: () => 0, tokenProgram: tp }).venue;
  } else if (l.venue === CPMM) {
    venue = L.cpmmVenue({ net, L: raw, program: r.program, quoteMint });
    const cfg = (await read([venue.keys[0][0].toBase58()]))[0];
    if (!cpmmConfigOk(cfg, net)) fail('The launch\'s Raydium fee tier is not a CPMM config open to new pools now: Finalize would fail. Refunds open at the deadline.');
  } else if (l.venue === DLMM) {
    venue = L.dlmmVenue({L:raw,quoteMint,program:r.program});
  } else { const nft = Keypair.generate(); signers.push(nft); venue = L.dammVenue({ net, L: raw, quoteMint, nftMint: nft.publicKey }); }
  const wsol = Keypair.generate(), pre = [...L.computeBudget()];
  let quoteSource = wsol.publicKey, associated = false;
  if (l.quote === SOL && l.venue === DLMM) {
    const temp = L.ata(L.authority(raw.key,r.program)[0],L.NATIVE_MINT,L.TOKEN);
    if (!(await read([String(temp)]))[0]) { associated = true; quoteSource = temp; }
  }
  if (l.quote === SOL && !associated) signers.push(wsol);
  let protocol;
  if (l.protocol) {
    const chk = await checkProtocol({ read, program: l.protocol.program }), dest = l.protocol.destination;
    if (!chk.frozen || chk.hash !== l.protocol.hash) fail('The protocol program is not frozen, or not of the pinned bytes: Finalize would fail. Refunds open at the deadline.');
    pre.push(M.createAta({ payer: wallet, owner: dest, mint: l.mint, tokenProgram: tp }));
    if (l.quote) pre.push(M.createAta({ payer: wallet, owner: dest, mint: r.usdc, tokenProgram: M.TOKEN }));

    protocol = { programData: chk.programData || spare(), token: M.ataAddress(dest, l.mint, tp), quote: l.quote ? M.ataAddress(dest, r.usdc, M.TOKEN) : spare() };
  }
  const ixs = [...pre, ...L.finalizePrelude({ program: r.program, L: raw, finalizer: wallet, wsol: quoteSource, associated, rent165: await rentOf(read, 165), lend: lend || L.LEND }),
    L.finalize({ program: r.program, net, L: raw, finalizer: wallet, tokenProgram: tp, quoteSource, venue, protocol })];
  // CPMM: LockLp in the same transaction, or (too large: with a protocol) in a second one right after
  let later = null;
  if (l.venue === CPMM) {
    const nft = Keypair.generate(), lk = L.lockLp({ program: r.program, net, L: raw, payer: wallet, nftMint: nft.publicKey });
    const lkSigners = l.terms.lpLock === 0 ? [nft] : [];
    if (txSize([...ixs, ...lk.instructions], wallet, alt) <= 1232) { ixs.push(...lk.instructions); signers.push(...lkSigners); }
    else later = { ixs: [...L.computeBudget(300000), ...lk.instructions], signers: lkSigners };
  }
  const size = txSize(ixs, wallet, alt);
  if (size > 1232) fail(`This Finalize is ${size} bytes, over the 1,232 a transaction can carry: nothing is sent.`);
  return { ixs, signers, read: r, size, later };
}

/** A CPMM AmmConfig as read: CPMM's, 236 bytes, its discriminator, open to new pools (what Finalize checks). */
export const cpmmConfigOk = (a, net) => !!a && a.owner === String(net.cpmm) && a.data.length === 236 && M.hex(Uint8Array.from(a.data).slice(0, 8)) === 'daf42168cbcb2b6f' && a.data[9] === 0;
/** A CPMM fee tier as read: { address, index, fee (the trade fee, of 10^6), open }. */
export const cpmmTier = (address, a) => { const d = new DataView(Uint8Array.from(a.data).buffer); return { address, index: d.getUint16(10, true), fee: Number(d.getBigUint64(12, true)), open: a.data[9] === 0 }; };
/** CPMM's fee tiers open to new pools among `addresses`, cheapest first, one per rate. */
export async function cpmmTiers({ read, pin, addresses }) {
  const net = netKey(pin), got = await read(addresses);
  // one per rate (Raydium has several configs of a rate): the lowest index, its standard one
  return addresses.map((k, i) => (cpmmConfigOk(got[i], net) ? cpmmTier(k, got[i]) : null)).filter(Boolean).sort((a, b) => a.fee - b.fee || a.index - b.index)
    .filter((t, i, all) => i === 0 || all[i - 1].fee !== t.fee);
}

/** CPMM, after a Finalize whose LockLp did not go (or went in a second transaction that failed): LockLp alone, by
 * anyone (`wallet` pays the locking program's new accounts). → { ixs, signers, read }. */
export async function lockLpTx({ read, pin, address, wallet, shown = null }) {
  const r = await readLaunch({ read, pin, address, wallet });
  await gate({ read, pin, program: r.program });
  compare(r, shown);
  if (r.l.venue !== CPMM || r.l.state !== L.FINALIZED || r.l.raw.lpDone !== 0) fail('On chain this launch\'s LP is not waiting to be locked or sent.');
  const nft = Keypair.generate(), lk = L.lockLp({ program: r.program, net: r.l.customQuote ? scheduledNet(r.usdc) : netKey(pin), L: r.l.raw, payer: wallet, nftMint: nft.publicKey });
  return { ixs: [...L.computeBudget(300000), ...lk.instructions], signers: r.l.terms.lpLock === 0 ? [nft] : [], read: r };
}

/** Who holds the LP's fee rights of a launched launch, as read: { kind: 'feeKey' | 'position' | 'lp' | null, mint,
 * holder (the destination recorded at Announce), held (the connected wallet holds it) }. */
export async function feeRights({ read, pin, r, wallet = null }) {
  const l = r.l, mint = l.lpKey;
  if (l.state !== L.FINALIZED || !mint || l.terms.lpLock === 2) return { kind: null };
  if (l.venue === DLMM) return {kind:'dlmm', position:mint, holder:l.terms.lpDest, held:!!wallet && wallet === l.terms.lpDest};
  const kind = l.venue === AMM_V2 ? 'nativePosition' : l.venue === DAMM ? 'position' : l.terms.lpLock === 0 ? 'feeKey' : 'lp';
  if (!wallet) return { kind, mint, holder: l.terms.lpDest, held: false };
  const tp = kind === 'position' ? M.TOKEN_2022 : M.TOKEN, [a] = await read([M.ataAddress(wallet, mint, tp)]), t = tokenOf(a, tp);
  return { kind, mint, holder: l.terms.lpDest, held: !!t && t.mint === mint && t.owner === wallet && t.amount > 0n };
}
/** The connected wallet claims the LP's share of the pool's fees: CPMM through Raydium's locking program (it holds the
 * fee key), DAMM v2 from the position (it holds the NFT). → { ixs, kind, read }. */
export async function feesTx({ read, pin, address, wallet, remove = false }) {
  const r = await readLaunch({ read, pin, address, wallet });
  if (r.l.venue===PUMP) fail('Pump.fun launches have no LP position. Review creator fees on Pump.fun.');
  const f = await feeRights({ read, pin, r, wallet }), net = r.l.customQuote ? scheduledNet(r.usdc) : netKey(pin);
  if (f.kind === 'dlmm') {
    if (!f.held || (remove && r.l.terms.lpLock !== 1)) fail('This wallet cannot perform that DLMM position action.');
    await gate({read,pin,program:r.program,quote:r.l.quote});
    const quoteMint = r.l.quote ? r.usdc : M.NATIVE_MINT, tokenProgram = r.mint.tokenProgram;
    return {kind:f.kind,read:r,ixs:[...L.computeBudget(600000),
      M.createAta({payer:wallet,owner:wallet,mint:r.l.mint,tokenProgram}),
      M.createAta({payer:wallet,owner:wallet,mint:quoteMint,tokenProgram:M.TOKEN}),
      L.dlmmManage({program:r.program,L:r.l.raw,owner:wallet,tokenProgram,quoteMint,remove})]};
  }
  if (remove) fail('Unsupported position withdrawal.');
  if (f.kind === 'nativePosition') fail('Collect the position fees from the Lean AMM v2 portfolio.');
  if (!f.kind || f.kind === 'lp') fail('This launch has no fee key or position to claim with: its LP was sent as tokens (claim from the venue) or burned.');
  if (!f.held) fail('This wallet does not hold this launch\'s fee key or position NFT.');
  const ixs = f.kind === 'feeKey' ? L.cpmmCollectFees({ net, L: r.l.raw, program: r.program, owner: wallet, feeKey: f.mint, tokenProgram: r.mint.tokenProgram })
    : L.dammClaimFees({ net, L: r.l.raw, owner: wallet, nftMint: f.mint, tokenProgram: r.mint.tokenProgram });
  return { ixs: [...L.computeBudget(400000), ...ixs], kind: f.kind, read: r };
}

/** A program as read: { loader, executable, frozen (upgradeable loader, no authority), authority, programData, bytes
 * (the program data after its 45-byte header; a loader-v2 program's data) } or { problem }. */
export async function readProgram({ read, program }) {
  if (!M.isKey(program)) return { problem: 'not an address' };
  const [p] = await read([program]);
  if (!p) return { problem: 'there is no account at this address' };
  if (p.owner === LOADER_V2) return { loader: 'v2', executable: !!p.executable, frozen: false, bytes: Uint8Array.from(p.data) };
  if (p.owner !== LOADER_UPG) return { problem: p.owner === 'LoaderV411111111111111111111111111111111111' ? 'a loader-v4 program: the launch program does not take one' : 'not a program of the upgradeable loader' };
  const d = Uint8Array.from(p.data);
  if (d.length < 36 || new DataView(d.buffer).getUint32(0, true) !== 2) return { problem: 'not a program account' };
  const pd = M.b58encode(d.slice(4, 36)), [a] = await read([pd]);
  const x = a && Uint8Array.from(a.data);
  if (!x || a.owner !== LOADER_UPG || x.length < 45 || new DataView(x.buffer).getUint32(0, true) !== 3) return { problem: 'its program data account is not there' };
  return { loader: 'upgradeable', executable: !!p.executable, frozen: x[12] === 0 && !!p.executable, programData: pd, authority: x[12] ? M.b58encode(x.slice(13, 45)) : null, bytes: x.slice(45) };
}
/** A protocol program as the launch's Finalize checks it: { frozen, authority, hash, size, programData, problem }.
 * Frozen here means an executable program of the upgradeable loader with no upgrade authority; a loader-v2 program is
 * not taken (lean-launch's checkFrozen still takes it on 2026-12-11: this page is the stricter of the two). `hash`: the
 * SHA-256 of the program data after the header, zeros and all, as the program hashes it. */
export async function checkProtocol({ read, program, withBuildHash = false }) {
  const r = await readProgram({ read, program });
  if (r.problem) return r;
  if (r.loader === 'v2') return { problem: 'a loader-v2 program: this page takes only an executable program of the upgradeable loader with no upgrade authority' };
  if (!r.executable) return { problem: 'the program account is not executable' };
  const hash = M.hex(M.sha256(r.bytes));
  const result = { frozen: r.frozen, loader: r.loader, programData: r.programData, authority: r.authority, hash, size: r.bytes.length };
  if (withBuildHash) {
    // Solana Verify removes trailing zero bytes. Never use its digest for the settlement pin.
    let end = r.bytes.length;
    while (end && r.bytes[end-1] === 0) end--;
    result.solanaVerifyHash = end === r.bytes.length ? hash : M.hex(M.sha256(r.bytes.subarray(0,end)));
  }
  return result;
}
/** F2 of a launch program against its pin: { frozen, authority, match } where match is true when the program data is
 * the pinned build (`build`: its SHA-256, `size`: its length) followed only by zeros; null when no build is pinned. */
export async function checkBuild({ read, prog }) {
  const r = await readProgram({ read, program: prog.program });
  if (r.problem) return { frozen: false, match: false, problem: r.problem };
  const b = r.bytes, match = prog.build ? b.length >= prog.size && M.hex(M.sha256(b.slice(0, prog.size))) === prog.build && b.slice(prog.size).every((x) => x === 0) : null;
  return { frozen: r.loader === 'upgradeable' && r.frozen, authority: r.authority, match, loader: r.loader };
}
const gates = new Map();
/** On mainnet nothing is built for a launch program that is not frozen and of its pinned build (read through the
 * nodes asked directly; a pass is remembered for the page's life: a frozen program cannot change). */
// Reuse the frozen lookup table. The two USDC fee accounts are added as
// static keys by the message compiler. Never replace the legacy table pins.
export const scheduledNet = L.scheduledNet;
export async function checkQuoteFees(read, sale, required=false) {
  const dest=L.quoteAccounts(sale);
  const net=L.NETS.mainnet;
  const fees=await read([String(dest.treasury),String(dest.buyback)]);
  for(const [i,owner] of [net.treasury,net.buyback].entries()){
    const a=fees[i];
    if(!a && required)fail("A fee account for the raise mint is missing. Settlement cannot be verified.");
    if(!a)continue; // idempotent ATA creation in the announcement
    const tp=sale.quoteTokenProgram||M.TOKEN, t=tokenOf(a,tp);
    if(!t || a.executable || !L.validQuoteAccount(a,tp,sale) || t.mint!==sale.quoteMint || t.owner!==owner || t.state!==1 ||
      a.data[72] || a.data[129])fail('The fee account for this quote mint is frozen or invalid.');
  }
}
async function checkUsdcFees(read, pin) {
  const net = scheduledNet();
  if (pin.usdc !== net.usdc) fail('Unexpected USDC mint.');
  const accounts = await read([net.treasuryUsdc, net.buybackUsdc]);
  for (const [i, owner] of [net.treasury, net.buyback].entries()) {
    const a = accounts[i], t = tokenOf(a, M.TOKEN);
    if (!t || a.executable || a.data.length !== 165 || t.mint !== net.usdc || t.owner !== owner || t.state !== 1)
      fail('The mainnet USDC fee accounts are missing, frozen or invalid. No transaction was prepared.');
  }
}
// Keep historical claims, refunds and position management available across venue upgrades.
async function checkDlmmRelease(read) {
  const [a] = await read([String(L.DLMM_DATA)]);
  const d = a && Buffer.from(a.data);
  if (a?.owner !== LOADER_UPG || d?.length !== 2229821 || d.readUInt32LE(0) !== 3 || d.readBigUInt64LE(4) !== 423977638n)
    fail('The tested Meteora DLMM deployment could not be verified. Check the venue before opening a sale. Existing refund deadlines are unchanged.');
}
export async function gate({ read, pin, program, quote = SOL }) {
  if (pin.cluster !== 'mainnet-beta') return;
  const prog = pin.programs.find((p) => p.program === program) || fail('not a pinned launch program'), k = `${program}:${prog.build}:${prog.size}`;
  if (quote === USDC) {
    if (!prog.scheduled) fail('This release supports SOL launches only.');
    if (!prog.customQuote) await checkUsdcFees(read, pin);
  }
  if (gates.get(k)) return;
  const c = await checkBuild({ read, prog });
  if (!(c.frozen && c.match)) fail(`On mainnet this page sends nothing to a launch program that is not frozen and of its pinned build (${!c.frozen ? 'it can still be upgraded, or could not be read' : prog.build ? 'its bytes on chain are not the pinned build' : 'no build is pinned for it in this site'}).`);
  gates.set(k, true);
}
/** A slot as this page counts it, not the backend's word: the check record and the preflight record it rests on (each
 * { record: text, signature }), both signed by the checker key in force of the market `config` read from the chain;
 * the check accepted, the preflight tagging `slot`, both about one statement and about `build`, the bytes pinned for the
 * program in this site. → { ok, why }. */
export function verifySlot({ check, preflight, config, cluster, slot, build, now }) {
  const a = checkRecord({ text: check.record, signature: check.signature, config, kind: 'check', cluster, now }), b = checkRecord({ text: preflight.record, signature: preflight.signature, config, kind: 'preflight', cluster, now });
  if (!a.ok || !b.ok) return { ok: false, why: a.why || b.why };
  if (a.record.result !== 'accepted') return { ok: false, why: 'the check record does not accept a proof' };
  if (b.record.slot !== slot || b.record.statement_hash !== a.record.statement_hash) return { ok: false, why: 'the preflight is not this slot\'s, or is about another statement' };
  if (!build || a.record.build_hash !== build || b.record.build_hash !== build) return { ok: false, why: build ? 'the records are about another build than the one pinned' : 'no build is pinned for the program' };
  return { ok: true, record: a.record };
}
/** Would a lamport payment of `amount` into `account` (as read) fail for leaving it below the rent of an empty account? */
export const belowRent = (acc, amount, minimum) => BigInt(amount) > 0n && (!acc || BigInt(acc.lamports) === 0n) && BigInt(amount) < minimum;
/** The SOL payments a Finalize makes to accounts that may be empty: the treasury and buyback cuts, and the protocol's
 * share. → [{ to, what, amount }] of those that would fail (each below the rent of an empty account, into one that holds nothing). */
export async function rentShort({ read, pin, l }) {
  if (l.quote !== SOL) return [];
  const s = split(l), net = netKey(pin), list = [[net.treasury, 'the treasury cut', s.treasury], [net.buyback, 'the buyback cut', s.buyback], ...(l.protocol ? [[l.protocol.destination, 'the protocol\'s share', s.protocol]] : [])];
  const [got, minimum] = await Promise.all([read(list.map(([k]) => k)), rentOf(read, 0)]);
  return list.map(([to, what, amount], i) => ({ to, what, amount, minimum, short: belowRent(got[i], amount, minimum) })).filter((x) => x.short);
}

/** What the launcher's token step reads: the mint, and the launcher's associated account of it. → { mint, held, problems,
 * fixes }: `fixes` are SetAuthority instructions the launcher's wallet can sign in the Announce transaction itself
 * (it holds that authority); `problems` are what nothing on this page can fix. */
export async function readToken({ read, mint, launcher, mintMode = 0, customToken = false }) {
  if (!M.isKey(mint)) return { problems: ['not an address'] };
  const [ma] = await read([mint]), m = mintOf(mint, ma);
  if (!m.program) return { problems: ['not a token mint on this cluster'] };
  const ataAddr = launcher ? M.ataAddress(launcher, mint, m.tokenProgram) : null, [ta] = ataAddr ? await read([ataAddr]) : [null];
  const source = ataAddr ? tokenOf(ta, m.tokenProgram) : null;
  const held = ataAddr ? source?.amount ?? 0n : null, problems = [], fixes = [];
  if (source?.state === 2) problems.push('The source token account is frozen. Thaw it before transferring the supply.');
  if (source && source.state !== 1 && source.state !== 2) problems.push('The source token account must be initialized.');
  const exts = m.program === '2022' ? m.extensions.filter((e) => e !== 'metadata pointer' && e !== 'token metadata') : [];
  if (!customToken && exts.length) problems.push(`its extensions (${exts.join(', ')}): the program takes metadata pointer and token metadata only`);
  if (![0,1,2].includes(mintMode) || typeof customToken !== 'boolean') problems.push('Invalid mint authority or token policy.');
  if (mintMode === 2 && !(customToken && m.mintAuthority)) problems.push('Retaining mint authority needs a custom token and a live mint authority.');
  if (m.supply === 0n) problems.push('its supply is 0');
  const token = {mint:m, ata:ataAddr, held, problems, fixes, name:selfName(ma?.data,mint), netSupply:m.supply};
  if (customToken) {
    const creatorMint = inspectCreatorMint(Uint8Array.from(ma.data));
    if (creatorMint.extensions.includes(9))
      problems.push('A non-transferable Token-2022 mint cannot fund a Fair Launch vault or AMM pool.');
    let epoch = 0n;
    if (creatorMint.transferFee) {
      const [clock] = await read([CLOCK]);
      if (clock?.owner !== 'Sysvar1111111111111111111111111111111111111' || clock?.data?.length !== 40)
        fail('A current epoch is required to calculate token transfer fees.');
      epoch = Buffer.from(clock.data).readBigUInt64LE(16);
    }
    Object.assign(token,{creatorMint, epoch, netSupply:netAmount(m.supply,creatorMint.transferFee,epoch)});
    if (m.supply && !token.netSupply) problems.push('The transfer fee leaves no tokens to allocate.');
  }
  if (!launcher) return {...token, unread:true};
  if (!customToken && m.freezeAuthority) { if (m.freezeAuthority === launcher) fixes.push({ kind: 1, to: null, what: 'revoke the freeze authority' }); else problems.push(`a freeze authority (${m.freezeAuthority}) that this wallet does not hold`); }
  if (mintMode === 0 && m.mintAuthority) { if (m.mintAuthority === launcher) fixes.push({ kind: 0, to: null, what: 'revoke the mint authority (no one can ever make more)' }); else problems.push(`a mint authority (${m.mintAuthority}) that this wallet does not hold`); }
  if (mintMode === 1 && m.mintAuthority !== launcher) problems.push('a protocol that receives the mint authority needs this wallet to hold it now (it moves to the launch\'s authority at Announce)');
  if (mintMode === 1) fixes.push({ kind: 0, to: 'authority', what: 'move the mint authority to the launch\'s authority (handed to the protocol at Finalize)' });
  if (launcher && held !== m.supply) problems.push(`this wallet's token account holds ${held} of the supply ${m.supply} base units: Announce moves the whole supply, so it must hold all of it`);
  return token;
}

// A local projection is only for a mint created by these exact instructions
// in the same transaction. Existing mints always go through readToken.
export function plannedToken(token, launcher, mintMode, customToken) {
  const {program,name,symbol,uri,decimals,supply,extensions={}} = token;
  const problems = LM.problems(token);
  if (![0,1,2].includes(mintMode) || typeof customToken !== 'boolean' ||
      (!customToken && (mintMode === 2 || Object.keys(extensions).length)))
    problems.push('Choose a supported mint authority and token policy.');
  if (problems.length) return {problems};
  const mint = {program,tokenProgram:program==='2022' ? M.TOKEN_2022 : M.TOKEN,
    decimals,supply,mintAuthority:launcher,freezeAuthority:extensions.freezeAuthority || null};
  const netSupply = netAmount(supply,extensions.transferFee);
  if (!netSupply) problems.push('The transfer fee leaves no tokens to allocate.');
  const fixes = mintMode === 2 ? [] : [{kind:0,to:mintMode===1?'authority':null,
    what:mintMode===1 ? "move mint authority to the launch for protocol handover" : "revoke mint authority"}];
  return {mint,name:{name,symbol,uri},netSupply,problems,fixes,
    ...(customToken ? {creatorMint:{...extensions,mintAuthority:launcher}} : {})};
}

/** Announce: { ixs, launch, auth, vault, program, fixes }. `t`: { quote, start, end, soft, hard, bps, table, team,
 * protocol, terms } as the wizard holds them (`terms`: the pool and LP terms, launch.js encodeTerms); `launch`: a fresh keypair's address (it signs). Every term is checked here as
 * Announce checks it (launch.js `checkTerms`), against the mint as read now and the cluster's notice. */
export async function announceTx({ read, pin, venue, launcher, launch, mint, newToken = null, t, walletCap = t.walletCap ?? 0n, walletCapBps = t.walletCapBps ?? 0, now = Math.floor(Date.now() / 1000) }) {
  needPin(pin);
  if (!creationVenues(pin).includes(venue)) fail('Unsupported settlement venue. No transaction can be prepared.');
  if (![SOL, USDC].includes(t.quote)) fail('Choose SOL or USDC.');
  const customSplit = t.customSplit === true, immediate = t.opensImmediately === true;
  const customQuote = t.customQuote === true, extendedQuote=t.extendedQuote===true;
  if(extendedQuote && (!customQuote || venue!==AMM_V2))fail('Extended quote assets require Lean AMM v2.');
  if (customQuote !== !!t.quoteMint) fail('Choose a supported raise mint explicitly.');
  const instant = customQuote || immediate || t.instant === true;
  if (customQuote) {
    if(pin.cluster!=='mainnet-beta'||t.quote!==USDC||!scheduledProgram(pin,venue,false,false,true,true,extendedQuote))
      fail('This venue has no active program for a custom raise token.');
    const info=await readQuote(read,t.quoteMint);
    if(info.extendedQuote!==extendedQuote || t.quoteFingerprint && JSON.stringify(quotePolicy(info))!==t.quoteFingerprint)
      fail("The raise token fee or hook configuration changed. Review the raise mint again.");
    if(t.quoteTokenProgram && t.quoteTokenProgram!==info.quoteTokenProgram)fail('The raise token program changed. Review the terms.');
    t={...t,venue,quoteInfo:info,quoteTokenProgram:info.quoteTokenProgram};
    if(info.decimals!==t.quoteDecimals)fail('The raise mint decimals changed. Check the caps again.');
    const issue=venueIssue(venue,{mint,quoteInfo:info,quoteTokenProgram:t.quoteTokenProgram,quoteMint:t.quoteMint,soft:t.soft,hard:t.hard,poolBps:t.bps,
      pool:t.table.find(([k])=>k===POOL)?.[1],binStep:t.terms.binStep,protocol:t.protocol});
    if(issue)fail(issue);
    await checkQuoteFees(read,t);
  }
  if (instant && !scheduledProgram(pin,venue,false,customSplit,true,customQuote,extendedQuote))
    fail('Instant and short-notice openings are unavailable for this venue. No transaction was prepared.');
  if (immediate !== (t.start === 0 || t.start === 0n))
    fail('Choose immediate opening or supply an absolute start time.');
  const duration = t.end == null || t.start == null ? null : BigInt(t.end) - BigInt(t.start);
  if (pin.cluster === 'mainnet-beta' && duration != null) {
    if (duration < L.MIN_WINDOW || duration > L.MAX_LEN)
      fail('Choose a contribution window between 24 hours and 30 days.');
    if (!immediate && BigInt(t.start) > BigInt(now) + L.MAX_DELAY)
      fail('Choose an opening within 30 days.');
  }
  if (!instant && customSplit && !scheduledProgram(pin,venue,false,true))
    fail('Custom token splits are unavailable for this venue. No transaction was prepared.');
  const scheduled = pin.cluster === 'mainnet-beta' && (instant || customSplit || venue === DLMM || venue === AMM_V2 || t.quote === USDC || Number(t.terms?.fill) === 1);
  const cap = BigInt(walletCap);
  if (!Number.isInteger(walletCapBps) || walletCapBps < 0 || walletCapBps > 10000 ||
      (t.walletCapBps != null && walletCapBps !== t.walletCapBps) || (walletCapBps && (cap || ![AMM_V2,DLMM].includes(venue))))
    fail('Select either a fixed wallet cap or a percentage on a supported Fair Launch release.');
  if (t.walletCap != null && cap !== BigInt(t.walletCap)) fail('The wallet limits disagree. Review the terms.');
  if (cap && (cap < L.quoteMinimum(t) || cap > BigInt(t.hard))) fail('The wallet limit must be between the minimum deposit and the hard cap.');
  const prog = scheduled
    ? scheduledProgram(pin, venue, !!(cap || walletCapBps), customSplit, instant, customQuote, extendedQuote) || fail(t.quote === USDC
      ? 'This venue currently supports SOL launches only. USDC is a preview.'
      : 'Scheduled first-come launches are in preview. An early-settling program will not be substituted.')
    : cap ? capProgram(pin, venue) || fail('Wallet limits are in preview. This venue has no active capped program.')
    : pin.programs.find((p) => p.venue === venue && !p.walletCaps && !p.scheduled) || fail('no launch program is pinned for this venue on this cluster');
  const mintMode = t.mintMode ?? t.protocol?.mintMode ?? 0, customToken = t.customToken ?? false;
  if (venue === AMM_V2) {
    L.checkV2Sale({...t, walletCapBps, poolBps:t.bps}, prog.configurableFees === true);
    if (prog.configurableFees) requireQuoteCollection(t.terms.ammV2Fees);
  } else if (mintMode === 2 || customToken || t.terms?.ammV2Fees) fail('Custom settings require Lean AMM v2.');
  const checks = {read, pin, program:prog.program, quote:t.quote};
  const verified = venue === AMM_V2 ? await verifyNative(checks) : await gate(checks);
  if (venue === DLMM) await checkDlmmRelease(read);
  const announce = sale => venue === DLMM ? L.announceDlmm({...sale,venue}) : venue === AMM_V2 ? announceV2(verified, {...sale, venue}) : L.announce(sale);
  const tok = newToken ? plannedToken(newToken,launcher,mintMode,customToken)
    : await readToken({ read, mint, launcher, mintMode, customToken });
  if (tok.problems.length) fail(`The token cannot be launched as it is: ${tok.problems.join('; ')}.`);
  const creation = newToken ? LM.createToken({...newToken,launcher,mint}) : null;
  if (creation) tok.ata = creation.ata;
  const m = tok.mint, burnt = BigInt(t.burn || 0);
  if (customSplit && burnt) fail('A custom token split must allocate every unit without a rounding burn.');
  if (burnt < 0n || burnt > 1n) fail('At most one base unit is burned to make the table exact.');
  const supply = netAmount(m.supply - burnt, tok.creatorMint?.transferFee, tok.epoch);
  // Preview the relative window at this clock. The program derives the
  // actual dates at execution, including time spent in the wallet prompt.
  const effectiveNow = BigInt(now) + (instant ? 0n : 30n);
  const code = L.checkTerms({ customSplit, instant, now:effectiveNow, notice:pin.notice,
    start:immediate ? effectiveNow : t.start, end:immediate ? effectiveNow + duration : t.end, soft: t.soft, hard: t.hard, poolBps: t.bps, table: t.table, supply, protocol: t.protocol, protocolDataLen: t.protocol ? (await checkProtocol({ read, program: t.protocol.program })).size + 45 : undefined });
  if (code) fail(`The terms are out of the program's rules: ${L.ERRORS[code]}.`);
  if (customSplit || extendedQuote) {
    const pool = t.table.reduce((sum,[k,n])=>k === POOL ? sum + BigInt(n) : sum,0n);
    const issue = openingIssue(pool, t.terms.ammV2Fees, tok.creatorMint?.transferFee, tok.epoch, t.soft, t.bps, t.protocol, t.quoteInfo);
    if (issue) fail(issue);
  }
  const pt = L.checkPoolTerms(venue, t.terms);
  if (pt) fail(`The pool and LP terms are out of the program's rules: ${L.ERRORS[pt]}.`);
  if (venue === CPMM && !cpmmConfigOk((await read([b58(t.terms.config)]))[0], netKey(pin))) fail('That Raydium fee tier is not a CPMM config open to new pools on this cluster.');
  if (!M.isKey(t.team) || !M.isKey(launch)) fail('not an address');
  const [auth] = authority(launch, prog.program), usdc = customQuote ? t.quoteMint : t.quote === USDC ? pin.usdc : null;
  if (mintMode === 2 && m.mintAuthority === auth) fail('The launch authority cannot retain mint authority.');
  if(customQuote && venue!==AMM_V2) {
    // External venues use a deterministic address for the pair. A fee tier
    // or pair may already be taken even when both mints are supported.
    const net=scheduledNet(t.quoteMint);
    const sale={...t,mint:new PublicKey(mint),key:launch,bump:L.authority(launch,prog.program)[1],
      poolBps:BigInt(t.bps),raised:BigInt(t.soft),hard:BigInt(t.hard),tPool:BigInt(t.table.find(([k])=>k===POOL)[1]),
      terms:{...t.terms,...(venue===CPMM?{config:new PublicKey(t.terms.config)}:{})}};
    const args={net,L:sale,program:prog.program,quoteMint:t.quoteMint};
    const {pool}=venue===CPMM?L.cpmmVenue(args):venue===DAMM?L.dammVenue({...args,nftMint:launch}):L.dlmmVenue(args);
    const [occupied]=await read([String(pool)]);
    if (occupied && (occupied.owner!==M.SYSTEM || occupied.data.length))
      fail("A pool already exists for this pair and configuration. Choose another pool or quote token.");
  }
  const fixes = tok.fixes.map((f) => setAuthority({ tokenProgram: m.tokenProgram, mint, holder: launcher, kind: f.kind, to: f.to === 'authority' ? auth : null }));
  const p = t.protocol, pc = p && await checkProtocol({ read, program: p.program });
  if (p && !(pc.frozen && pc.hash === p.hash)) fail('Announce checks the protocol program now: it must be frozen and of the pinned bytes.');
  const ixs = [...(creation?.ixs ?? []), ...(burnt ? [burn({ tokenProgram: m.tokenProgram, account: tok.ata, mint, owner: launcher, amount: burnt })] : []), ...fixes, M.createAccount({ from: launcher, to: launch, space: L.LAUNCH_SIZE, owner: prog.program }), M.createAta({ payer: launcher, owner: auth, mint, tokenProgram: m.tokenProgram }),
    ...(usdc ? [M.createAta({ payer: launcher, owner: auth, mint: usdc, tokenProgram: t.quoteTokenProgram||M.TOKEN })] : []),
    ...L.quoteFeeAtas({payer:launcher,L:t}),
    announce({ ...(customQuote?{extendedQuote,customQuote,venue,quoteMint:t.quoteMint,quoteDecimals:t.quoteDecimals,quoteTokenProgram:t.quoteTokenProgram}:{}), program: prog.program, walletCap: cap, walletCapBps, projectRef: t.projectRef, quote: t.quote, launch, launcher, launcherToken: tok.ata, mint, tokenProgram: m.tokenProgram, team: t.team, usdc, start: t.start, end: t.end, soft: t.soft, hard: t.hard, poolBps: t.bps,
      table: t.table, terms: t.terms, mintMode, customToken, protocol: p && { program: p.program, hash: Uint8Array.from(p.hash.match(/../g), (h) => parseInt(h, 16)), seed: p.seed, bump: p.destBump, mintMode, programData: pc.programData } })];
  await addTokenHook(ixs.at(-1),read,{hook:tok.creatorMint?.transferHook,source:tok.ata,mint,
    destination:M.ataAddress(auth,mint,m.tokenProgram),authority:launcher,amount:m.supply-burnt});
  return { ixs, launch, auth, vault: M.ataAddress(auth, mint, m.tokenProgram), program: prog.program, fixes: tok.fixes, ...(creation ? {creation} : {}),
    ...(customToken ? {creatorMint:tok.creatorMint, epoch:tok.epoch} : {}) };
}

/** Addresses of a program's accounts matching `filters`, asked of every node in `urls` (getProgramAccounts, no data):
 * the union of those that answer. Only addresses come from here: every account is then read through `rpcReader`. */
export async function scan(urls, fetchFn, program, filters) {
  const got = await Promise.allSettled([...new Set(urls || [])].map(async (u) => {
    const r = await fetchFn(u, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ jsonrpc: '2.0', id: 1, method: 'getProgramAccounts', params: [program, { encoding: 'base64', commitment: 'confirmed', dataSlice: { offset: 0, length: 0 }, filters }] }) });
    const j = await r.json();
    if (j.error || !Array.isArray(j.result)) throw new Error(j.error?.message || 'no answer');
    return j.result.map((x) => x.pubkey);
  }));
  const ok = got.filter((g) => g.status === 'fulfilled');
  if (!ok.length) fail(`no node answered the search (${got[0]?.reason?.message || 'no node'})`);
  return [...new Set(ok.flatMap((g) => g.value))].filter(M.isKey);
}

// Address discovery only. Some otherwise reliable account readers reject
// getProgramAccounts entirely. Don't spend their budget on every release.
// Every discovered account is checked separately by the caller.
export async function findAddresses(urls, fetchFn, program, filters) {
  const [first,...backup] = [...new Set(urls || [])];
  const bounded = (url,options) => fetchFn(url,{...options,redirect:"error",signal:AbortSignal.timeout(4500)});
  if (first) {
    try { return await scan([first],bounded,program,filters); }
    catch { /* Try the other configured readers before reporting a gap. */ }
  }
  return scan(backup,bounded,program,filters);
}
