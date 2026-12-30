// sBPF v3 only. Check that the loader and the pinned Lean instruction
// decoder see the same text, then require a separate signed proof.
const TEXT = 0x100000000n;
const EXIT = 0x95;

/** Pass the complete ProgramData payload after the loader header, including
 * any deployment padding. Never trim zeroes or trust a supplied .text slice.
 * Accept either stripped ELF or the exact section layout emitted by LeanSVM.
 */
function image(bytes) {
  if (!(bytes instanceof Uint8Array) || bytes.length < 128 || bytes.length > 10 * 1024 * 1024) return null;
  const b = new Uint8Array(bytes);
  const v = new DataView(b.buffer);
  const u16 = i => v.getUint16(i, true);
  const u32 = i => v.getUint32(i, true);
  const u64 = i => v.getBigUint64(i, true);
  const zero = (start, end) => !b.subarray(start, end).some(x => x !== 0);
  // ELF64, little endian, System V, ET_DYN, EM_BPF.
  if (u32(0) !== 0x464c457f || u32(4) !== 0x00010102 || !zero(8, 16) ||
      u16(16) !== 3 || u16(18) !== 247 || u32(20) !== 1 ||
      u64(32) !== 64n || u32(48) !== 3 || u16(52) !== 64 || u16(54) !== 56) return null;
  const phnum = u16(56);
  if ((phnum !== 1 && phnum !== 2) || b.length < 64 + 56 * phnum) return null;
  // The loader gets the executable range from PT_LOAD, not section names.
  // At most one read-only segment, then precisely one execute-only segment.
  const ro = phnum === 2;
  const start = 64 + 56 * phnum;
  let end = start, offset = start;
  for (let i = 0; i < phnum; i++) {
    const h = 64 + 56 * i, code = i === phnum - 1, addr = code ? TEXT : 0n;
    const size = u64(h + 32);
    if (u32(h) !== 1 || u32(h + 4) !== (code ? 1 : 4) || u64(h + 8) !== BigInt(end) ||
        u64(h + 16) !== addr || u64(h + 24) !== addr || u64(h + 40) !== size ||
        u64(h + 48) !== 8n || !size || size % 8n || size > BigInt(b.length - end)) return null;
    if (code) offset = end;
    end += Number(size);
  }
  const count = (end - offset) / 8, entryBytes = u64(24) - TEXT;
  if (entryBytes < 0n || entryBytes >= BigInt(end - offset) || entryBytes % 8n) return null;

  if (u64(40) === 0n) {
    if (u16(58) || u16(60) || u16(62) || !zero(end)) return null;
  } else {
    // Optional compiler metadata must agree byte for byte with the segments.
    // No dynamic, relocation, symbol, additional code or writable sections.
    const names = ro ? "\0.rodata\0.text\0.shstrtab\0" : "\0.text\0.shstrtab\0";
    const shoff = Math.ceil((end + names.length) / 8) * 8;
    const n = phnum + 2;
    if (u64(40) !== BigInt(shoff) || u16(58) !== 64 || u16(60) !== n || u16(62) !== n - 1 ||
        shoff + 64 * n > b.length || !zero(end + names.length, shoff + 64) ||
        !zero(shoff + 64 * n)) return null;
    for (let i = 0; i < names.length; i++) if (b[end + i] !== names.charCodeAt(i)) return null;
    function section(index, name, type, flags, addr, off, size, align) {
      const h = shoff + index * 64;
      return u32(h) === names.indexOf(name) && u32(h + 4) === type && u64(h + 8) === flags &&
        u64(h + 16) === addr && u64(h + 24) === BigInt(off) && u64(h + 32) === BigInt(size) &&
        !u64(h + 40) && u64(h + 48) === align && !u64(h + 56);
    }
    if ((ro && !section(1, ".rodata", 1, 2n, 0n, start, offset - start, 8n)) ||
        !section(phnum, ".text", 1, 6n, TEXT, offset, end - offset, 8n) ||
        !section(n - 1, ".shstrtab", 3, 0n, 0n, end, names.length, 1n)) return null;
  }

  return {b, v, u32, offset, count, entry:Number(entryBytes / 8n)};
}

// The exact allowlist in Kit v0.2.0 Spec/Sbpf.lean:syscall and the checker's
// sbpfScan. All other syscalls (including Rust invoke_signed) are unsupported.
const INVOKE_C = 0xa22b9c85;
const MODELLED = new Set([
  0x207559bd, 0x5c2a3178, 0x52ba5096, 0x7ef088ca, 0x717cc4a3,
  0x3770fb22, 0x5fdcde31, 0x11f49d86, 0xd56b5fe9, INVOKE_C,
]);

/** Eligibility for a separate proof over Spec.Built.prog. This scan alone
 * does not establish the theorem. noCpi concerns the entire text, even dead
 * code. This wider profile permits writes to memory and program-owned state.
 */
export function inspectModelCode(bytes) {
  const parsed = image(bytes);
  if (!parsed) return null;
  const {b, v, u32, offset, count, entry} = parsed;
  // The only zero opcode permitted is the second word of an LDDW. Never
  // allow a branch, direct call or ELF entry to start on a continuation.
  const target = i => i >= 0 && i < count && b[offset + 8 * i] !== 0;
  if (!target(entry)) return null;
  const opcodes = new Array(count);
  let noCpi = true;
  for (let i = 0; i < count; i++) {
    const pc = offset + 8 * i;
    const op = b[pc], dst = b[pc + 1] & 15, src = b[pc + 1] >> 4;
    const cls = op & 7, kind = op & 0xf0, reg = op & 8;
    const off = v.getInt16(pc + 2, true), imm = u32(pc + 4);
    opcodes[i] = op;
    if (src > 10 || dst > 10 || (dst === 10 && cls !== 2 && cls !== 3)) return null;
    if (op === 0x18) { // LDDW, exactly two words
      if (src || off || i + 1 >= count || u32(pc + 8)) return null;
      opcodes[++i] = 0;
    } else if (cls === 1 || cls === 2 || cls === 3) { // load, store immediate or store register
      if ((op & 0xe0) !== 0x60 || (cls === 2 ? src : imm)) return null;
    } else if (cls === 4 || cls === 7) { // ALU32 and ALU64
      if (kind > 0xc0 || off || (reg ? imm : src)) return null;
      if (kind === 0x80 && (reg || imm)) return null; // negation
      if (!reg && (kind === 0x30 || kind === 0x90) && !imm) return null;
      if (!reg && (kind === 0x60 || kind === 0x70 || kind === 0xc0) &&
          imm >= (cls === 4 ? 32 : 64)) return null;
    } else if (op === EXIT) {
      if (dst || src || off || imm) return null;
    } else if (op === 0x85) {
      if (dst || off || src > 1) return null;
      if (src === 1) {
        if (!target(i + 1 + v.getInt32(pc + 4, true))) return null;
      } else {
        if (!MODELLED.has(imm)) return null;
        if (imm === INVOKE_C) noCpi = false;
      }
    } else if (cls === 5 || cls === 6) { // JMP64, JMP32
      if (!target(i + 1 + off)) return null;
      if (op === 0x05) {
        if (dst || src || imm) return null;
      } else if (!kind || kind === 0x80 || kind === 0x90 || kind > 0xd0 || (reg ? imm : src)) return null;
    } else return null;
  }
  if (opcodes[count - 1] !== EXIT && opcodes[count - 1] !== 0x05) return null;
  return {version:3, offset, count, opcodes, noCpi};
}
