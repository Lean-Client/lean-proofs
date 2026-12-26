// Toly's percolator round 17 on the fixture "mainnet" (web/src/roundSeeds.js, web/src/outsideBounty.js): the five
// programs (small ELFs, so their hashes differ from the certified ones unless `certified` names the fixture's own),
// the exchange, markets, pools and portfolios, USDC's mint, a receipt of Lean Client's in each insurance pool and the
// $LEAN escrow's token account.
import { createHash } from "node:crypto";
import { setProgram, setAccount } from "./world.mjs";
import * as M from "../../web/src/market.js";
import { R17, EXTRAS, leanAccount } from "../../web/src/outsideBounty.js";

const X = EXTRAS[R17.id], CORE = R17.programs[0].address, INS = R17.programs[1].address;
export const USDC = "EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v", DEX = "EihABDRHvU5LT32tdUQ1cTHBJAzA7JjwbZpzuX3XZWFn", TOKEN = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA";
export const MARKETS = [
  { symbol: "BTC", market: "CxAoBc5mTAE3VcUx5ZryAwkXLX7zf2GBkcBiqyR9Nt8w", insurance: "J7ZQ9jJCm24LekawJW2Qc4q5js8s59Pf77Qh5bcYjib4", buffer: "2J7cABMLpN1RCB2xk7ZyNU5c7eWN6BLwg8jWGqe2PjXL" },
  { symbol: "ETH", market: "8iK7WHxgPLoRr5w8WvQ3JTBGDYvhTk4L8LDqm7rcsfFk", insurance: "Bmf9bGAttVm8mQgoRMpzaN46hwGhtbh6dzvUuDk8mxVY", buffer: "4tykzQeecrd7xAEyK1yNke4jNyqM4aaaAnjCeWhonNhN" },
];
export const CAPITAL = [155_495_895n, 9_396_463n, 7_948_884n, 3_449_723_340n];
/** An ELF of `body` bytes: a 64-byte header naming one section header at its end (which ends in zeros). */
export function elf(body) {
  const b = Buffer.alloc(64 + body.length + 64); b.write("\x7fELF", 0, "latin1"); b.writeBigUInt64LE(BigInt(64 + body.length), 0x28); b.writeUInt16LE(64, 0x3a); b.writeUInt16LE(1, 0x3c);
  Buffer.from(body).copy(b, 64); return b;
}
export const fixtureSo = (p) => elf(`the ${p.name} build `.repeat(50));
export const fixtureSha = (p) => createHash("sha256").update(fixtureSo(p)).digest("hex");
const rec = (tag, size, fields) => { const d = Buffer.alloc(size); d.write(tag, 0, "latin1"); for (const [o, v] of fields) typeof v === "string" ? d.set(M.b58decode(v), o) : d.writeBigUInt64LE(BigInt(v), o); return d; };
export function addRound17(w, { deposit = 1_000_000_000n, lean = 1_000_000_000_000n } = {}) {
  for (const p of R17.programs) setProgram(w, p.address, { so: fixtureSo(p), authority: null, slot: 485_668_031 });
  setAccount(w, DEX, { owner: CORE, lamports: 1e7, data: (() => { const d = rec("PDEX", 80, [[8, USDC]]); d[5] = 6; return d; })() });
  setAccount(w, USDC, { owner: TOKEN, lamports: 1e7, data: (() => { const d = Buffer.alloc(82); d[44] = 6; d[45] = 1; return d; })() });
  for (const m of MARKETS) {
    setAccount(w, m.market, { owner: CORE, lamports: 1e7, data: rec("MKTP", 456, [[368, 647_400_000n + deposit], [392, 647_401_000n]]) });
    for (const [k, kind, shares] of [[m.insurance, 0, 647_400_000n + deposit], [m.buffer, 1, 647_401_000n]]) {
      const d = rec("INSP", 168, [[16, shares], [88, m.market], [120, USDC]]); d[5] = kind;
      setAccount(w, k, { owner: INS, lamports: 1e7, data: d });
    }
    if (deposit) setAccount(w, M.b58encode(M.sha256(Buffer.from(`receipt ${m.symbol}`))), { owner: INS, lamports: 1e7, data: rec("INSR", 128, [[8, deposit], [16, m.insurance], [48, X.depositor]]) });
  }
  R17.prizes.filter((p) => p.kind === "percolator_portfolio").forEach((p, i) => setAccount(w, p.address, { owner: CORE, lamports: 1e7, data: (() => { const d = rec("PFLO", 904, [[8, DEX], [104, CAPITAL[i]]]); d[136] = 1; return d; })() }));
  setAccount(w, leanAccount(), { owner: "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb", lamports: 1e7, data: rec("", 170, [[0, X.leanMint], [32, X.leanEscrow], [64, lean]]) });
}
