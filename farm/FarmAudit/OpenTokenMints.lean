import FarmAudit.OpenSettlementFrame
namespace FarmAudit.Guard.Opening.Probe
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

private theorem mint_bytes (hm : Machine s pid) (full : ∀ i < 8, Full s i)
    (v : FundedAt s e after f r) (i : Nat) (pos : 0 < i) (hi : i < 8) :
    Kit.bytesAt (packet s e).cpiState.mem (entry s i+88) 32 = Kit.bytesAt s.mem (entry s i+88) 32 := by
  apply bytesAt_eq_iff.mpr
  intro k hk
  have regs (j : Nat) (small : j < 8) : InRegion (entry s j) := (hm.laid.2 _ (Nat.le_of_lt (full j small).1)).1
  have gap {a b : Nat} (ab : a < b) (hb : b < 8) : (entry s a).toNat + 10336 ≤ (entry s b).toNat := by
    have := entry_apart hm.laid ab (Nat.le_of_lt (full b hb).1) (full a (by omega)); omega
  have posGap := gap pos hi
  rw [entry_zero] at posGap
  change 0x400000008 + 10336 ≤ _ at posGap
  obtain ⟨_,up⟩ := regs i hi
  have addr : (entry s i+88+k.toUInt64).toNat = (entry s i).toNat+88+k := by
    simp only [UInt64.toNat_add,UInt64.toNat_ofNat',UInt64.reduceToNat]; omega
  have sep (j : Nat) (hj : j < 8) : Kit.Outside (entry s i+88+k.toUInt64) (entry s j+152) := by
    obtain ⟨_,uj⟩ := regs j hj
    unfold Kit.Outside
    simp only [UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,addr,UInt64.toNat_add,UInt64.reduceToNat]
    rcases Nat.lt_trichotomy i j with h|eq|h
    · have := gap h hj; left; omega
    · subst j; left; omega
    · have := gap h hi; right; omega
  exact protected_cpi v _ ⟨by omega,Or.inr (by omega),sep 2 (by decide),sep 3 (by decide)⟩

set_option maxRecDepth 4096 in
theorem token_mints (hm : Machine s pid) (full : ∀ i < 8, Full s i) (ld : Loads c s)
    (ck : CheckedOpen pid s c) (v : FundedAt s e after f r) :
    ∀ i, i = 2 ∨ i = 3 → 72 ≤ (chainAccount s c i).len.toNat →
      tokenMint (chainAccount s c i) = keyAt s (entry s 4) := by
  let x := packet s e
  let src := viewInfo x 3 0x200002f10
  let mint := viewInfo x 4 0x200002f48
  let dst := viewInfo x 2 0x200002f80
  let auth := viewInfo x 5 0x200002fb8
  have z := visit hm full v
  have infos : x.invocation.infos = [src,mint,dst,auth] := by rw [decoded_instruction]; rfl
  have key : Kit.bytesAt x.cpiState.mem x.invocation.progKeyPtr 32 = keyAt s (entry s 6) := by
    rw [decoded_instruction]; exact packet_key hm full v 6 (by decide)
  obtain ⟨len,op,_,_⟩ := decoded_payload x
  have finish {P : Kit.Mem → UInt64 → UInt64 → Prop} {k}
      (spec : Kit.TransferCheckedSpecFor P x.cpiState.cpiHandler k) (pk : Kit.key x.cpiState x.invocation.progKeyPtr = k)
      (valid : P x.cpiState.mem mint.dataPtr mint.dataLen) :=
    spec _ _ src mint dst auth [] pk (by rw [len]; decide) op infos valid z.response
  have checked : Kit.TransferCheckedDone x.cpiState.mem x.invocation src mint dst auth x.response.2 := by
    rcases ck.2.1.program with classic|extended
    · exact finish (P := fun _ _ _ => True) (by rw [z.handler]; exact hm.token) (tokenProgram_key_iff.mpr (key.trans classic)) trivial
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
      exact finish (P := fun mem p n => Mint2022Ok (fun j => mem (p+j)) n)
        (by rw [z.handler]; exact hm.token2022) (token2022_key_iff.mpr (key.trans extended)) valid
  intro i idx sz
  have fi := full i (by rcases idx with rfl|rfl <;> decide)
  have cp : Kit.bytesAt x.cpiState.mem (entry s i+88) 32 = Kit.bytesAt x.cpiState.mem (entry s 4+8) 32 := by
    rcases idx with rfl|rfl
    · exact checked.2.1
    · exact checked.1
  unfold tokenMint
  rw [ld_key ld fi 0 (by rw [← ld_len ld fi]; change 0+32 ≤ (chainAccount s c i).len.toNat; omega),UInt64.add_zero]
  exact (mint_bytes hm full v i (by rcases idx with rfl|rfl <;> decide) (by rcases idx with rfl|rfl <;> decide)).symm.trans (cp.trans (packet_key hm full v 4 (by decide)))

end FarmAudit.Guard.Opening.Probe
