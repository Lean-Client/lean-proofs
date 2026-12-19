import FarmAudit.OpenReturnEvidence
namespace FarmAudit.Guard.Opening
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

def openWrites (s : SvmState) : List (UInt64 × Nat) :=
  [(entry s 0+88,152),(entry s 2+152,8),(entry s 3+152,8)]

set_option maxRecDepth 4096 in
theorem return_frame (v : FundedAt s e after f r) (ret : OpenReturn pid s e after) :
    LeanFarms.Frame s after 0x400000000 (openWrites s) := by
  intro a lo outside
  have acc := outside (entry s 0+88,152) (List.mem_cons_self ..)
  have tok (i : Nat) (eq : (entry s i+152,8) ∈ openWrites s) : Kit.Outside a (entry s i+152) := by
    obtain h|h := outside _ eq
    · left; exact UInt64.lt_iff_toNat_lt.mpr h
    · right; apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_add]; exact Nat.le_trans (Nat.mod_le ..) h
  have prot : Probe.Protected s a := ⟨lo,acc,tok 2 (by simp [openWrites]),tok 3 (by simp [openWrites])⟩
  exact (ret.inputs a lo).trans (Probe.protected_base v a prot)

theorem other_accounts (hm : Machine s pid) (full : ∀ i < 8, Full s i) (ld : Loads c s)
    (st : Stores c s after c') (v : FundedAt s e after f r) (ret : OpenReturn pid s e after)
    (k : Key) (h0 : k ≠ keyAt s (entry s 0)) (h2 : k ≠ keyAt s (entry s 2))
    (h3 : k ≠ keyAt s (entry s 3)) : (c' k).Same (c k) := by
  by_cases hk : ∃ i, Full s i ∧ keyAt s (entry s i) = k
  · obtain ⟨i,hi,rfl⟩ := hk
    have n0 : i ≠ 0 := fun eq => h0 (eq ▸ rfl)
    have n2 : i ≠ 2 := fun eq => h2 (eq ▸ rfl)
    have n3 : i ≠ 3 := fun eq => h3 (eq ▸ rfl)
    have hw : ∀ w ∈ openWrites s, Hw s i [] w := by
      intro w mem
      simp only [openWrites,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl
      · exact hw_other hm.laid hi (full 0 (by decide)) n0 88 152 (by decide) []
      · exact hw_other hm.laid hi (full 2 (by decide)) n2 152 8 (by decide) []
      · exact hw_other hm.laid hi (full 3 (by decide)) n3 152 8 (by decide) []
    exact (sameExcept_of_frame hm.laid (by decide : (0x400000000 : UInt64).toNat ≤ 0x400000000)
      (return_frame v ret) ld st hi hw).same
  · rw [st.2 k (fun i hi eq => hk ⟨i,hi,eq⟩)]
    exact Account.Same.refl _

end FarmAudit.Guard.Opening
