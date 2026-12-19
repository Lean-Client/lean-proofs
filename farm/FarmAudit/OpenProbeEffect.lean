import FarmAudit.OpenProbeMemory
namespace FarmAudit.Guard.Opening.Probe
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

private theorem inside_byte {s t : SvmState} {a b : UInt64} (h : t.readU64 b = s.readU64 b) (inside : ¬ Kit.Outside a b) :
    t.mem a = s.mem a := by
  unfold Kit.Outside at inside
  simp only [UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,UInt64.toNat_add,UInt64.reduceToNat] at inside
  let j := a.toNat - b.toNat
  have ja : j < 8 := by dsimp [j]; omega
  have addr : b + j.toUInt64 = a := by
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add,UInt64.toNat_ofNat']
    have al := a.toNat_lt
    dsimp [j]; omega
  simpa only [addr] using (mem_of_readU64_eq h j ja)

private theorem same_memory {t after : SvmState} {a b : UInt64} (eff : TransferEffect t after a b 0) :
    after.mem = t.mem := by
  have src := eff.debit
  have dst := eff.credit
  change _ = _ - 0 at src
  change _ = _ + 0 at dst
  funext k
  by_cases hs : Kit.Outside k a
  · by_cases hd : Kit.Outside k b
    · exact eff.frame k hs hd
    · exact inside_byte (UInt64.toNat_inj.mp dst) hd
  · exact inside_byte (UInt64.toNat_inj.mp src) hs

private theorem apply_zero {P : Kit.Mem → UInt64 → UInt64 → Prop} {x : Tx} {id : UInt64 × UInt64 × UInt64 × UInt64}
    (v : Visit x after) (spec : Kit.TransferCheckedSpecFor P x.cpiState.cpiHandler id)
    (key : Kit.key x.cpiState x.invocation.progKeyPtr = id)
    (valid : P x.cpiState.mem mint.dataPtr mint.dataLen)
    (infos : x.invocation.infos = [src,mint,dst,auth])
    (apart : Kit.Apart (src.dataPtr+64) (dst.dataPtr+64))
    (sizes : src.dataLen ≤ 10485760 ∧ dst.dataLen ≤ 10485760) : after.mem = x.cpiState.mem := by
  obtain ⟨len,op,zero,_⟩ := decoded_payload x
  obtain ⟨_,_,_,_,debit,_,credit,_,frame⟩ := Kit.sysInvokeSignedC_transferChecked spec v.invoke
    (show x.invocation = _ from rfl) key (by rw [len]; decide) op infos apart sizes valid
  change x.cpiState.readU64 (x.invocation.dataPtr+1) = 0 at zero
  change _ = _ - (x.cpiState.readU64 (x.invocation.dataPtr+1)).toNat at debit
  change _ = _ + (x.cpiState.readU64 (x.invocation.dataPtr+1)).toNat at credit
  rw [zero] at debit credit
  exact same_memory (a := src.dataPtr+64) (b := dst.dataPtr+64) ⟨debit,credit,frame⟩

set_option maxRecDepth 4096 in
theorem unchanged (hm : Machine s pid) (full : ∀ i < 8, Full s i) (ld : Loads c s)
    (ck : CheckedOpen pid s c) (v : FundedAt s e after f r) (z : Visit (packet s e) after) :
    after.mem = (packet s e).cpiState.mem := by
  let x := packet s e
  let src := viewInfo x 3 0x200002f10
  let mint := viewInfo x 4 0x200002f48
  let dst := viewInfo x 2 0x200002f80
  let auth := viewInfo x 5 0x200002fb8
  have infos : x.invocation.infos = [src,mint,dst,auth] := by rw [decoded_instruction]; rfl
  have key : Kit.bytesAt x.cpiState.mem x.invocation.progKeyPtr 32 = keyAt s (entry s 6) := by
    rw [decoded_instruction]; exact packet_key hm full v 6 (by decide)
  have sz (i : Nat) (hi : i < 8) : x.base.readU64 (entry s i + 80) ≤ 10485760 := by
    rw [base_len hm full v i hi]; exact UInt64.le_iff_toNat_le.mpr (entry_len hm.laid (full i hi))
  have apart : Kit.Apart (src.dataPtr+64) (dst.dataPtr+64) := by
    have gap := entry_apart hm.laid (i := 2) (j := 3) (by decide) (Nat.le_of_lt (full 3 (by decide)).1) (full 2 (by decide))
    have bound (i : Nat) (hi : i < 8) : (entry s i).toNat + 2^24 < 2^64 := (hm.laid.2 _ (Nat.le_of_lt (full i hi).1)).1.2
    have := bound 2 (by decide)
    have := bound 3 (by decide)
    change Kit.Apart (entry s 3+88+64) (entry s 2+88+64)
    unfold Kit.Apart
    simp only [UInt64.le_iff_toNat_le,UInt64.toNat_add,UInt64.reduceToNat]
    exact ⟨Or.inr (by omega),by omega,by omega⟩
  have sizes : src.dataLen ≤ 10485760 ∧ dst.dataLen ≤ 10485760 := ⟨sz 3 (by decide),sz 2 (by decide)⟩
  rcases ck.2.1.program with classic|extended
  · exact apply_zero (x := x) (P := fun _ _ _ => True) z (by rw [z.handler]; exact hm.token)
      (tokenProgram_key_iff.mpr (key.trans classic)) trivial infos apart sizes
  · have ml : mint.dataLen = (chainAccount s c 4).len :=
      (base_len hm full v 4 (by decide)).trans (ld_len ld (full 4 (by decide))).symm
    have valid : Mint2022Ok (fun j => x.cpiState.mem (mint.dataPtr+j)) mint.dataLen := by
      rw [ml]
      apply Mint2022Ok.congr _ ck.2.1.mint
      intro j hj
      have read := (ld 4 (full 4 (by decide))).2.2 j hj
      have region : InRegion (entry s 4) := (hm.laid.2 _ (Nat.le_of_lt (full 4 (by decide)).1)).1
      have size := entry_len hm.laid (full 4 (by decide))
      rw [ld_len ld (full 4 (by decide))] at hj
      have small := UInt64.lt_iff_toNat_lt.mp hj
      obtain ⟨_,up⟩ := region
      have lower : (entry s 4).toNat ≤ (entry s 4+88+j).toNat := by
        simp only [UInt64.toNat_add,UInt64.reduceToNat]; omega
      exact read.trans (protected_cpi v _ (later_safe hm full lower)).symm
    exact apply_zero (x := x) (P := fun mem p n => Mint2022Ok (fun j => mem (p+j)) n) z
      (by rw [z.handler]; exact hm.token2022) (token2022_key_iff.mpr (key.trans extended)) valid infos apart sizes

end FarmAudit.Guard.Opening.Probe
