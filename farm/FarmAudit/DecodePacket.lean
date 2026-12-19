import FarmAudit.InvokeReturn
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

def viewInfo (x : ExitPacket) (i : Nat) (p : UInt64) : CpiAccountInfo :=
  let a := x.account i
  ⟨p,a+8,a+72,x.base.readU64 (a+80),a+88,a+40,x.base.mem (a+1) != 0,x.base.mem (a+2) != 0⟩

private def decodeInfo (e : SvmState) (p : UInt64) : CpiAccountInfo :=
  ⟨p,e.readU64 p,e.readU64 (p+8),e.readU64 (p+16),e.readU64 (p+24),e.readU64 (p+32),
    e.mem (p+48) != 0,e.mem (p+49) != 0⟩

private theorem info4 (x : ExitPacket) : decodeInfo x.cpiState 0x200002f10 = viewInfo x 4 0x200002f10 := by
  have w0 : x.cpiState.readU64 0x200002f10 = x.account 4 + 8 := image_word x.base _ (writesInvokeFrame x) rfl
  have w1 : x.cpiState.readU64 0x200002f18 = x.account 4 + 72 := image_word x.base _ (writesInvokeFrame x) rfl
  have w2 : x.cpiState.readU64 0x200002f20 = x.base.readU64 (x.account 4 + 80) := image_word x.base _ (writesInvokeFrame x) rfl
  have w3 : x.cpiState.readU64 0x200002f28 = x.account 4 + 88 := image_word x.base _ (writesInvokeFrame x) rfl
  have w4 : x.cpiState.readU64 0x200002f30 = x.account 4 + 40 := image_word x.base _ (writesInvokeFrame x) rfl
  have w5 : x.cpiState.readU8 0x200002f40 = x.base.readU8 (x.account 4 + 1) := (image_byte x.base 0x200002f40 (writesInvokeFrame x) (v := (x.base.readU8 (x.account 4 + 1)).toUInt64.toUInt8) rfl).trans (UInt8.toUInt8_toUInt64 _)
  have w6 : x.cpiState.readU8 0x200002f41 = x.base.readU8 (x.account 4 + 2) := (image_byte x.base 0x200002f41 (writesInvokeFrame x) (v := (x.base.readU8 (x.account 4 + 2)).toUInt64.toUInt8) rfl).trans (UInt8.toUInt8_toUInt64 _)
  generalize he : x.cpiState = e at w0 w1 w2 w3 w4 w5 w6 ⊢
  unfold decodeInfo viewInfo
  change CpiAccountInfo.mk _ (e.readU64 0x200002f10) (e.readU64 0x200002f18) (e.readU64 0x200002f20) (e.readU64 0x200002f28) (e.readU64 0x200002f30) (e.readU8 0x200002f40 != 0) (e.readU8 0x200002f41 != 0) = _
  rw [w0,w1,w2,w3,w4,w5,w6]; rfl

private theorem info5 (x : ExitPacket) : decodeInfo x.cpiState 0x200002f48 = viewInfo x 5 0x200002f48 := by
  have w0 : x.cpiState.readU64 0x200002f48 = x.account 5 + 8 := image_word x.base _ (writesInvokeFrame x) rfl
  have w1 : x.cpiState.readU64 0x200002f50 = x.account 5 + 72 := image_word x.base _ (writesInvokeFrame x) rfl
  have w2 : x.cpiState.readU64 0x200002f58 = x.base.readU64 (x.account 5 + 80) := image_word x.base _ (writesInvokeFrame x) rfl
  have w3 : x.cpiState.readU64 0x200002f60 = x.account 5 + 88 := image_word x.base _ (writesInvokeFrame x) rfl
  have w4 : x.cpiState.readU64 0x200002f68 = x.account 5 + 40 := image_word x.base _ (writesInvokeFrame x) rfl
  have w5 : x.cpiState.readU8 0x200002f78 = x.base.readU8 (x.account 5 + 1) := (image_byte x.base 0x200002f78 (writesInvokeFrame x) (v := (x.base.readU8 (x.account 5 + 1)).toUInt64.toUInt8) rfl).trans (UInt8.toUInt8_toUInt64 _)
  have w6 : x.cpiState.readU8 0x200002f79 = x.base.readU8 (x.account 5 + 2) := (image_byte x.base 0x200002f79 (writesInvokeFrame x) (v := (x.base.readU8 (x.account 5 + 2)).toUInt64.toUInt8) rfl).trans (UInt8.toUInt8_toUInt64 _)
  generalize he : x.cpiState = e at w0 w1 w2 w3 w4 w5 w6 ⊢
  unfold decodeInfo viewInfo
  change CpiAccountInfo.mk _ (e.readU64 0x200002f48) (e.readU64 0x200002f50) (e.readU64 0x200002f58) (e.readU64 0x200002f60) (e.readU64 0x200002f68) (e.readU8 0x200002f78 != 0) (e.readU8 0x200002f79 != 0) = _
  rw [w0,w1,w2,w3,w4,w5,w6]; rfl

private theorem info3 (x : ExitPacket) : decodeInfo x.cpiState 0x200002f80 = viewInfo x 3 0x200002f80 := by
  have w0 : x.cpiState.readU64 0x200002f80 = x.account 3 + 8 := image_word x.base _ (writesInvokeFrame x) rfl
  have w1 : x.cpiState.readU64 0x200002f88 = x.account 3 + 72 := image_word x.base _ (writesInvokeFrame x) rfl
  have w2 : x.cpiState.readU64 0x200002f90 = x.base.readU64 (x.account 3 + 80) := image_word x.base _ (writesInvokeFrame x) rfl
  have w3 : x.cpiState.readU64 0x200002f98 = x.account 3 + 88 := image_word x.base _ (writesInvokeFrame x) rfl
  have w4 : x.cpiState.readU64 0x200002fa0 = x.account 3 + 40 := image_word x.base _ (writesInvokeFrame x) rfl
  have w5 : x.cpiState.readU8 0x200002fb0 = x.base.readU8 (x.account 3 + 1) := (image_byte x.base 0x200002fb0 (writesInvokeFrame x) (v := (x.base.readU8 (x.account 3 + 1)).toUInt64.toUInt8) rfl).trans (UInt8.toUInt8_toUInt64 _)
  have w6 : x.cpiState.readU8 0x200002fb1 = x.base.readU8 (x.account 3 + 2) := (image_byte x.base 0x200002fb1 (writesInvokeFrame x) (v := (x.base.readU8 (x.account 3 + 2)).toUInt64.toUInt8) rfl).trans (UInt8.toUInt8_toUInt64 _)
  generalize he : x.cpiState = e at w0 w1 w2 w3 w4 w5 w6 ⊢
  unfold decodeInfo viewInfo
  change CpiAccountInfo.mk _ (e.readU64 0x200002f80) (e.readU64 0x200002f88) (e.readU64 0x200002f90) (e.readU64 0x200002f98) (e.readU64 0x200002fa0) (e.readU8 0x200002fb0 != 0) (e.readU8 0x200002fb1 != 0) = _
  rw [w0,w1,w2,w3,w4,w5,w6]; rfl

private theorem info6 (x : ExitPacket) : decodeInfo x.cpiState 0x200002fb8 = viewInfo x 6 0x200002fb8 := by
  have w0 : x.cpiState.readU64 0x200002fb8 = x.account 6 + 8 := image_word x.base _ (writesInvokeFrame x) rfl
  have w1 : x.cpiState.readU64 0x200002fc0 = x.account 6 + 72 := image_word x.base _ (writesInvokeFrame x) rfl
  have w2 : x.cpiState.readU64 0x200002fc8 = x.base.readU64 (x.account 6 + 80) := image_word x.base _ (writesInvokeFrame x) rfl
  have w3 : x.cpiState.readU64 0x200002fd0 = x.account 6 + 88 := image_word x.base _ (writesInvokeFrame x) rfl
  have w4 : x.cpiState.readU64 0x200002fd8 = x.account 6 + 40 := image_word x.base _ (writesInvokeFrame x) rfl
  have w5 : x.cpiState.readU8 0x200002fe8 = x.base.readU8 (x.account 6 + 1) := (image_byte x.base 0x200002fe8 (writesInvokeFrame x) (v := (x.base.readU8 (x.account 6 + 1)).toUInt64.toUInt8) rfl).trans (UInt8.toUInt8_toUInt64 _)
  have w6 : x.cpiState.readU8 0x200002fe9 = x.base.readU8 (x.account 6 + 2) := (image_byte x.base 0x200002fe9 (writesInvokeFrame x) (v := (x.base.readU8 (x.account 6 + 2)).toUInt64.toUInt8) rfl).trans (UInt8.toUInt8_toUInt64 _)
  generalize he : x.cpiState = e at w0 w1 w2 w3 w4 w5 w6 ⊢
  unfold decodeInfo viewInfo
  change CpiAccountInfo.mk _ (e.readU64 0x200002fb8) (e.readU64 0x200002fc0) (e.readU64 0x200002fc8) (e.readU64 0x200002fd0) (e.readU64 0x200002fd8) (e.readU8 0x200002fe8 != 0) (e.readU8 0x200002fe9 != 0) = _
  rw [w0,w1,w2,w3,w4,w5,w6]; rfl

def exitInfos (x : ExitPacket) := [viewInfo x 4 0x200002f10,viewInfo x 5 0x200002f48,viewInfo x 3 0x200002f80,viewInfo x 6 0x200002fb8]

private theorem instructionShape (e : SvmState) : decodeCpiInvocation e.mem 0x200002ea8 0x200002f10 4 0x200001ff0 1 = CpiInvocation.mk (e.readU64 0x200002ea8) (e.readU64 0x200002eb0) (e.readU64 0x200002eb8) (e.readU64 0x200002ec0) (e.readU64 0x200002ec8) [decodeInfo e 0x200002f10,decodeInfo e 0x200002f48,decodeInfo e 0x200002f80,decodeInfo e 0x200002fb8] 0x200001ff0 1 := rfl
theorem decoded_instruction (x : ExitPacket) :
    x.invocation = ⟨x.account 7+8,0x200002ed0,4,0x200002ff0,10,exitInfos x,0x200001ff0,1⟩ := by
  have w0 : x.cpiState.readU64 0x200002ea8 = x.account 7+8 := image_word x.base _ (writesInvokeFrame x) rfl
  have w1 : x.cpiState.readU64 0x200002eb0 = 0x200002ed0 := image_word x.base _ (writesInvokeFrame x) rfl
  have w2 : x.cpiState.readU64 0x200002eb8 = 4 := image_word x.base _ (writesInvokeFrame x) rfl
  have w3 : x.cpiState.readU64 0x200002ec0 = 0x200002ff0 := image_word x.base _ (writesInvokeFrame x) rfl
  have w4 : x.cpiState.readU64 0x200002ec8 = 10 := image_word x.base _ (writesInvokeFrame x) rfl
  change decodeCpiInvocation x.cpiState.mem 0x200002ea8 0x200002f10 4 0x200001ff0 1 = _
  rw [instructionShape]
  rw [w0,w1,w2,w3,w4,info4,info5,info3,info6]; rfl

def exitMetas (x : ExitPacket) : List Kit.Meta :=
  [⟨x.account 4+8,true,false⟩,⟨x.account 5+8,false,false⟩,
   ⟨x.account 3+8,true,false⟩,⟨x.account 6+8,false,true⟩]

private theorem metaShape (e : SvmState) : Kit.decodeMetas e.mem 0x200002ed0 4 = [⟨e.readU64 0x200002ed0,e.readU8 0x200002ed8 != 0,e.readU8 0x200002ed9 != 0⟩,⟨e.readU64 0x200002ee0,e.readU8 0x200002ee8 != 0,e.readU8 0x200002ee9 != 0⟩,⟨e.readU64 0x200002ef0,e.readU8 0x200002ef8 != 0,e.readU8 0x200002ef9 != 0⟩,⟨e.readU64 0x200002f00,e.readU8 0x200002f08 != 0,e.readU8 0x200002f09 != 0⟩] := rfl
theorem decoded_metas (x : ExitPacket) :
    Kit.decodeMetas x.cpiState.mem x.invocation.metasPtr x.invocation.metasLen.toNat = exitMetas x := by
  rw [decoded_instruction]
  have k0 : x.cpiState.readU64 0x200002ed0 = x.account 4+8 := image_word x.base _ (writesInvokeFrame x) rfl
  have w0 : x.cpiState.readU8 0x200002ed8 = 1 := image_byte x.base _ (writesInvokeFrame x) rfl
  have s0 : x.cpiState.readU8 0x200002ed9 = 0 := image_byte x.base _ (writesInvokeFrame x) rfl
  have k1 : x.cpiState.readU64 0x200002ee0 = x.account 5+8 := image_word x.base _ (writesInvokeFrame x) rfl
  have w1 : x.cpiState.readU8 0x200002ee8 = 0 := image_byte x.base _ (writesInvokeFrame x) rfl
  have s1 : x.cpiState.readU8 0x200002ee9 = 0 := image_byte x.base _ (writesInvokeFrame x) rfl
  have k2 : x.cpiState.readU64 0x200002ef0 = x.account 3+8 := image_word x.base _ (writesInvokeFrame x) rfl
  have w2 : x.cpiState.readU8 0x200002ef8 = 1 := image_byte x.base _ (writesInvokeFrame x) rfl
  have s2 : x.cpiState.readU8 0x200002ef9 = 0 := image_byte x.base _ (writesInvokeFrame x) rfl
  have k3 : x.cpiState.readU64 0x200002f00 = x.account 6+8 := image_word x.base _ (writesInvokeFrame x) rfl
  have w3 : x.cpiState.readU8 0x200002f08 = 0 := image_byte x.base _ (writesInvokeFrame x) rfl
  have s3 : x.cpiState.readU8 0x200002f09 = 1 := image_byte x.base _ (writesInvokeFrame x) rfl
  change Kit.decodeMetas x.cpiState.mem 0x200002ed0 4 = _
  rw [metaShape]
  rw [k0,w0,s0,k1,w1,s1,k2,w2,s2,k3,w3,s3]; rfl

theorem decoded_payload (x : ExitPacket) : x.invocation.dataLen = 10 ∧ x.cpiState.mem x.invocation.dataPtr = 12 ∧
    x.cpiState.readU64 (x.invocation.dataPtr+1) = x.amount ∧ x.cpiState.mem (x.invocation.dataPtr+9) = x.decimals := by
  have op : x.cpiState.readU8 0x200002ff0 = 12 := image_byte x.base _ (writesInvokeFrame x) rfl
  have amt : x.cpiState.readU64 0x200002ff1 = x.amount := image_word x.base _ (writesInvokeFrame x) rfl
  have dec : x.cpiState.readU8 0x200002ff9 = x.decimals :=
    (image_byte x.base 0x200002ff9 (writesInvokeFrame x) (v := x.decimals.toUInt64.toUInt8) rfl).trans (UInt8.toUInt8_toUInt64 _)
  rw [decoded_instruction]
  generalize he : x.cpiState = e at op amt dec ⊢
  exact ⟨rfl,op,amt,dec⟩
end FarmAudit
