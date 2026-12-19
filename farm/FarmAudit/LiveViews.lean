import FarmAudit.PacketViews
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

theorem token_from_view {A : Account} {t : SvmState} {i : CpiAccountInfo}
    (same : A.Same (view t a)) (len : i.dataLen = A.len) (owp : i.ownerPtr = a+40) (dp : i.dataPtr = a+88)
    (ow : A.owner = prog) (plain : Plain (A.owner = token2022ProgramId) A.data A.len)
    (st : A.u8 108 = 1) (nat : A.u32 109 = 0) : TokenInfo prog t.mem i := by
  unfold TokenInfo
  rw [len,owp,dp,← ow]
  have size := (LeanFarms.Plain.le plain).1
  refine ⟨same.1.symm,LeanFarms.Plain.congr same.2.2 plain,?_,?_⟩
  · exact (same.u8 (o := 108) (Nat.le_trans (by decide) size)).symm.trans st
  · have h := same.u32 (o := 109) (Nat.le_trans (by decide) size)
    rw [LeanFarms.view_u32] at h
    exact h.symm.trans nat

theorem mint_from_view {A : Account} {t : SvmState} {i : CpiAccountInfo}
    (same : A.Same (view t a)) (len : i.dataLen = A.len) (owp : i.ownerPtr = a+40) (dp : i.dataPtr = a+88)
    (ow : A.owner = prog) (st : A.u8 45 = 1)
    (cases : (prog = tokenProgramId ∧ A.len = 82) ∨
      (prog = token2022ProgramId ∧ MintLayout2022 A.data A.len ∧ Mint2022Ok A.data A.len)) :
    MintInfo prog t.mem i := by
  have size : 46 ≤ A.len.toNat := by
    rcases cases with h | h
    · rw [h.2]; decide
    · rcases h.2.1 with e | h
      · rw [e]; decide
      · have := UInt64.lt_iff_toNat_lt.mp h.1
        change 165 < _ at this
        omega
  unfold MintInfo
  rw [len,owp,dp]
  exact ⟨same.1.symm.trans ow,(same.u8 (o := 45) size).symm.trans st,
    cases.elim Or.inl (fun h => Or.inr ⟨h.1,LeanFarms.MintLayout2022.congr same.2.2 h.2.1,
      LeanFarms.Mint2022Ok.congr same.2.2 h.2.2⟩)⟩

theorem serial_info (ip acc len : UInt64) (sg wr : Bool) (hip : ip.toNat + 24 ≤ 0x400000000)
    (rg : InRegion acc) (sz : len.toNat ≤ 10485760) :
    InInput ⟨ip,acc+8,acc+72,len,acc+88,acc+40,sg,wr⟩ := by
  obtain ⟨lo,hi⟩ := rg
  have e : (acc+8).toNat = acc.toNat+8 := by rw [UInt64.toNat_add]; change (_+8)%_ = _; omega
  refine ⟨⟨?_,?_,?_,?_,?_,hip⟩,?_⟩
  · show acc+40 = acc+8+32; rw [UInt64.add_assoc]; rfl
  · show acc+72 = acc+8+64; rw [UInt64.add_assoc]; rfl
  · show acc+88 = acc+8+80; rw [UInt64.add_assoc]; rfl
  · change 0x400000000 ≤ (acc+8).toNat; rw [e]; omega
  · change (acc+8).toNat + 128 < _; rw [e]; omega
  · change (acc+8).toNat + 80 + len.toNat ≤ _; rw [e]; omega

end FarmAudit
