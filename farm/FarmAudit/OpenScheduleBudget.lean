import FarmAudit.OpenScheduleClock
namespace FarmAudit.Guard.Opening
open LeanSVM Spec Spec.Built FarmSafety Parser
attribute [local simp] step Src.get alu64 jumpTaken load Spec.set

abbrev span (s : SvmState) := ends s - begins s
abbrev product (s : SvmState) := rate s * span s

structure AtWrite (s : SvmState) (r : Nat → UInt64) : Prop where
  budget : r 3 = product s
  rateWord : r 7 = rate s
  farm : r 6 = entry s 0
  stake : r 8 = entry s 7
  reward : r 9 = entry s 3
  stack : r 10 = 0x200002000

private theorem start_window (b : AtBudget s e r) (ret : f.ret = 191)
    (h : Halts lean_farms.insns ⟨r,1836,[f],e⟩ (.exit 0 after)) :
    s.slot ≤ begins s ∧ begins s < ends s ∧
    ∃ u, u 7 = rate s ∧ u 6 = entry s 0 ∧ u 8 = entry s 7 ∧ u 9 = entry s 3 ∧ u 10 = 0x200002000 ∧ Halts lean_farms.insns ⟨u,1840,[f],e⟩ (.exit 0 after) := by
  obtain ⟨slot,startTime,rateWord,farm,stake,reward,stack,sw,ew⟩ := b
  by_cases late : begins s < s.slot
  · repeat (rw [halts_iff] at h; simp [*] at h)
  by_cases backwards : ends s ≤ begins s
  · repeat (rw [halts_iff] at h; simp [*] at h)
  iterate 4 (rw [halts_iff] at h; simp [*] at h)
  refine ⟨UInt64.le_iff_toNat_le.mpr ?_,UInt64.lt_iff_toNat_lt.mpr ?_,_,?_,?_,?_,?_,?_,h⟩
  · rw [UInt64.lt_iff_toNat_lt] at late; omega
  · rw [UInt64.le_iff_toNat_le] at backwards; omega
  all_goals assumption

private theorem exact_product (a d : UInt64) (check : (a*d)/a = d) :
    (a*d).toNat = a.toNat*d.toNat := by
  have q := congrArg UInt64.toNat check
  rw [UInt64.toNat_div] at q
  have lo := Nat.div_mul_le_self (a*d).toNat a.toNat
  rw [q,Nat.mul_comm] at lo
  exact Nat.le_antisymm (by rw [UInt64.toNat_mul]; exact Nat.mod_le ..) lo

theorem accepted_budget (r : Nat → UInt64) (b : AtBudget s e r) (ret : f.ret = 191)
    (h : Halts lean_farms.insns ⟨r,1836,[f],e⟩ (.exit 0 after)) :
    s.slot ≤ begins s ∧ begins s < ends s ∧
    0 < LeanFarms.budgetOf s (dataPtr s) ∧ (product s).toNat = LeanFarms.budgetOf s (dataPtr s) ∧
    ∃ u, AtWrite s u ∧ Halts lean_farms.insns ⟨u,1861,[f],e⟩ (.exit 0 after) := by
  have sw := b.startWord
  have ew := b.endWord
  obtain ⟨start,ending,v,rv,farm,stake,reward,stack,h⟩ := start_window b ret h
  have order := UInt64.lt_iff_toNat_lt.mp ending
  by_cases z : rate s = 0
  · repeat (rw [halts_iff] at h; simp [*] at h)
  iterate 9 (rw [halts_iff] at h; simp [*] at h)
  by_cases mismatch : product s / rate s = span s
  case neg =>
    change ¬ (rate s * (ends s - begins s)) / rate s = ends s - begins s at mismatch
    repeat (rw [halts_iff] at h; simp [*] at h)
  have val := exact_product _ _ mismatch
  have sub : (span s).toNat = (ends s).toNat - (begins s).toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt order))
  have eq : (product s).toNat = LeanFarms.budgetOf s (dataPtr s) := val.trans (congrArg (fun n => (rate s).toNat*n) sub)
  have nz : 0 < LeanFarms.budgetOf s (dataPtr s) := by
    change 0 < (rate s).toNat * ((ends s).toNat - (begins s).toNat)
    apply Nat.mul_pos _ (by omega)
    exact Nat.pos_of_ne_zero (fun eq => z (UInt64.toNat_inj.mp eq))
  have nonzero : rate s * (ends s - begins s) ≠ 0 := by
    intro heq
    change product s = 0 at heq
    rw [heq] at eq
    change 0 = _ at eq
    omega
  change rate s * (ends s - begins s) / rate s = ends s - begins s at mismatch
  iterate 5 (rw [halts_iff] at h; simp [*] at h)
  refine ⟨start,ending,nz,eq,_,?_,h⟩
  exact ⟨rfl,rv,farm,stake,reward,stack⟩

end FarmAudit.Guard.Opening
