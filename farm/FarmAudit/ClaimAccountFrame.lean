import FarmAudit.ClaimInputFrame
namespace FarmAudit.Guard.Pay.Invoke
open LeanSVM Spec Spec.Built FarmSafety Parser
open LeanFarms

def Changes (c c' : Chain) (s : SvmState) : Prop :=
  let key := fun i => keyAt s (entry s i)
  LeanFarms.SameExcept (c' (key 0)) (c (key 0)) [(144,8),(128,8),(120,8),(112,8)] ∧
  LeanFarms.SameExcept (c' (key 1)) (c (key 1)) [(96,8),(88,8),(80,8)] ∧
  (∀ k, k ≠ key 0 → k ≠ key 1 → k ≠ key 3 → k ≠ key 4 → (c' k).Same (c k))

theorem account_changes (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 2)
    (ok : (ofBuild lean_farms).run s after) (st : Stores c s after c') : Changes c c' s := by
  obtain ⟨hF,_⟩ := classify_success s hm.laid ok
  have hl := hm.laid
  have hf := claim_frame hm ld tag ok
  simp only [ledgerRanges,List.cons_append,List.nil_append] at hf
  have hsp : (0x400000000 : UInt64).toNat ≤ 0x400000000 := by decide
  refine ⟨LeanFarms.sameExcept_of_frame hl hsp hf ld st (hF 0 (by decide)) (by hw_tac),
    LeanFarms.sameExcept_of_frame hl hsp hf ld st (hF 1 (by decide)) (by hw_tac),?_⟩
  intro k h0 h1 h3 h4
  by_cases hk : ∃ i, Full s i ∧ keyAt s (entry s i) = k
  · obtain ⟨i,hi,rfl⟩ := hk
    have n0 : i ≠ 0 := fun e => h0 (e ▸ rfl)
    have n1 : i ≠ 1 := fun e => h1 (e ▸ rfl)
    have n3 : i ≠ 3 := fun e => h3 (e ▸ rfl)
    have n4 : i ≠ 4 := fun e => h4 (e ▸ rfl)
    exact (LeanFarms.sameExcept_of_frame hl hsp hf ld st hi (rs := []) (by hw_tac)).same
  · rw [st.2 k (fun i hi e => hk ⟨i,hi,e⟩)]; exact Account.Same.refl _
end FarmAudit.Guard.Pay.Invoke
