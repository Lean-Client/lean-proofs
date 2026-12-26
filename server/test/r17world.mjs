// Toly's percolator round 17 on the fixture "mainnet" (web/src/outsideBounty.js): the five programs (small ELFs, so
// their hashes differ from the certified ones), the markets, pools and portfolios, a receipt of Lean Client's in each
// insurance pool and the $LEAN escrow's token account.
import { setProgram, setAccount } from "./world.mjs";
import * as M from "../../web/src/market.js";
import { R17, leanAccount } from "../../web/src/outsideBounty.js";

const CORE = R17.programs[0].address, INS = R17.programs[1].address;
/** An ELF of `body` bytes: a 64-byte header naming one section header at its end (which ends in zeros). */
export function elf(body) {
  const b = Buffer.alloc(64 + body.length + 64); b.write("\x7fELF", 0, "latin1"); b.writeBigUInt64LE(BigInt(64 + body.length), 0x28); b.writeUInt16LE(64, 0x3a); b.writeUInt16LE(1, 0x3c);
  Buffer.from(body).copy(b, 64); return b;
}
const rec = (tag, size, fields) => { const d = Buffer.alloc(size); d.write(tag, 0, "latin1"); for (const [o, v] of fields) typeof v === "string" ? d.set(M.b58decode(v), o) : d.writeBigUInt64LE(BigInt(v), o); return d; };
export function addRound17(w, { deposit = 1_000_000_000n, lean = 1_000_000_000_000n } = {}) {
  for (const p of R17.programs) setProgram(w, p.address, { so: elf(`the ${p.name} build `.repeat(50)), authority: null, slot: 485_668_031 });
  for (const m of R17.markets) {
    setAccount(w, m.market, { owner: CORE, lamports: 1e7, data: rec("MKTP", 456, [[368, 647_400_000n + deposit], [392, 647_401_000n]]) });
    setAccount(w, m.insurance, { owner: INS, lamports: 1e7, data: rec("INSP", 168, [[16, 647_400_000n + deposit], [88, m.market]]) });
    setAccount(w, m.buffer, { owner: INS, lamports: 1e7, data: rec("INSP", 168, [[16, 647_401_000n], [88, m.market]]) });
    if (deposit) setAccount(w, M.b58encode(M.sha256(Buffer.from(`receipt ${m.symbol}`))), { owner: INS, lamports: 1e7, data: rec("INSR", 128, [[8, deposit], [16, m.insurance], [48, R17.depositor]]) });
  }
  R17.portfolios.forEach(([, k], i) => setAccount(w, k, { owner: CORE, lamports: 1e7, data: (() => { const d = rec("PFLO", 904, [[104, [155_495_895n, 9_396_463n, 7_948_884n, 3_449_723_340n][i]]]); d[136] = 1; return d; })() }));
  setAccount(w, leanAccount(), { owner: "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb", lamports: 1e7, data: rec("", 170, [[0, R17.leanMint], [32, R17.leanEscrow], [64, lean]]) });
}
