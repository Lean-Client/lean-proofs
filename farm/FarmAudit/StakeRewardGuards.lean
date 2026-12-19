import FarmAudit.StakeAccrualContract
namespace FarmAudit.Guard.Staking.Settle
open LeanSVM Spec Spec.Built FarmSafety Parser

def CallerStack (fs : List Frame) : Prop :=
  ∃ g f, fs = [g,f] ∧ ∃ k : Route, g.ret = k.returnPC ∧ f.ret = 168

theorem reject_settle (r : Nat → UInt64) (code : r 1 = 0x1800000000) (callers : CallerStack fs)
    (h : Halts lean_farms.insns ⟨r,772,fs,e⟩ (.exit 0 after)) : False := by
  obtain ⟨g,f,rfl,k,back,ret⟩ := callers
  exact reject_settlement k ret back code h

theorem no_error_block (pc : Nat) (instr : lean_farms.insns.getD pc .bad = .lddw 1 0x1800000000)
    (jump : lean_farms.insns.getD (pc+2) .bad = .ja 772) (callers : CallerStack fs)
    (r : Nat → UInt64) (h : Halts lean_farms.insns ⟨r,pc,fs,e⟩ (.exit 0 after)) : False := by
  rw [halts_iff] at h; simp only [step,instr] at h
  rw [halts_iff] at h; simp only [step,jump] at h
  exact reject_settle _ rfl callers h

theorem settle_guard (pc src : Nat) (instr : lean_farms.insns.getD pc .bad = .jmp true 0xb0 src (.reg 3) dest)
    (err : lean_farms.insns.getD (pc+1) .bad = .lddw 1 0x1800000000)
    (br : lean_farms.insns.getD (pc+1+2) .bad = .ja 772) (callers : CallerStack fs)
    (r : Nat → UInt64) (h : Halts lean_farms.insns ⟨r,pc,fs,e⟩ (.exit 0 after)) :
    r src ≤ r 3 ∧ Halts lean_farms.insns ⟨r,dest,fs,e⟩ (.exit 0 after) := by
  rw [halts_iff] at h
  by_cases pass : r src ≤ r 3
  · have yes : jumpTaken 176 (r src) (r 3) = true := decide_eq_true pass
    simp only [step,instr,Src.get,ite_true,yes] at h
    exact ⟨pass,h⟩
  · have no : jumpTaken 176 (r src) (r 3) = false := decide_eq_false pass
    simp only [step,instr,Src.get,ite_true,no,Bool.false_eq_true,ite_false] at h
    exact False.elim (no_error_block _ err br callers r h)

theorem settle_borrow (r : Nat → UInt64) (callers : CallerStack fs)
    (h : Halts lean_farms.insns ⟨r,716,fs,e⟩ (.exit 0 after)) :
    borrow (r 2) (r 5) ≤ r 3 - r 7 ∧
    ∃ u, u 1 = borrow (r 2) (r 5) ∧ u 2 = r 2 ∧ u 3 = r 3 - r 7 ∧ u 4 = r 4 ∧
      u 5 = r 5 ∧ SavedRegs r u ∧ Halts lean_farms.insns ⟨u,725,fs,e⟩ (.exit 0 after) := by
  have st := h
  rw [halts_iff] at st; simp [step,alu64,Src.get] at st
  by_cases noBorrow : r 5 ≤ r 2
  · iterate 2 (rw [halts_iff] at st; simp [step,Src.get,jumpTaken,alu64,Spec.set,noBorrow] at st)
    obtain ⟨test,tail⟩ := settle_guard 721 1 lean_farms_721 lean_farms_722 lean_farms_724 callers _ st
    refine ⟨?_,_,?_,?_,?_,?_,?_,?_,tail⟩
    · simp [borrow,noBorrow]
    · simp [borrow,noBorrow,Spec.set]
    all_goals first | rfl | exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · iterate 3 (rw [halts_iff] at st; simp [step,Src.get,jumpTaken,alu64,Spec.set,noBorrow] at st)
    obtain ⟨test,tail⟩ := settle_guard 721 1 lean_farms_721 lean_farms_722 lean_farms_724 callers _ st
    refine ⟨?_,_,?_,?_,?_,?_,?_,?_,tail⟩
    · simpa [borrow,noBorrow,Spec.set] using test
    · simp [borrow,noBorrow,Spec.set]
    all_goals first | rfl | exact ⟨rfl,rfl,rfl,rfl,rfl⟩
theorem settle_whole (r : Nat → UInt64) (callers : CallerStack fs)
    (h : Halts lean_farms.insns ⟨r,725,fs,e⟩ (.exit 0 after)) :
    ∃ u, u 7 = r 4 * (r 3 - r 1) ∧
      (u 7).toNat = (r 4).toNat * (r 3 - r 1).toNat ∧
      u 2 = r 2 ∧ u 4 = r 4 ∧ u 5 = r 5 ∧ u 6 = r 6 ∧ u 8 = r 8 ∧ u 10 = r 10 ∧
      Halts lean_farms.insns ⟨u,741,fs,e⟩ (.exit 0 after) := by
  by_cases zero : r 4 = 0
  · iterate 2 (rw [halts_iff] at h; simp [step,jumpTaken,Src.get,alu64,zero] at h)
    refine ⟨_,?_,?_,?_,?_,?_,?_,?_,?_,h⟩
    · simp [Spec.set,zero]
    · simp [Spec.set,zero]
    all_goals rfl
  · iterate 8 (rw [halts_iff] at h; simp [step,jumpTaken,Src.get,alu64,Spec.set,zero] at h)
    by_cases check : r 4 * (r 3 - r 1) / r 4 = r 3 - r 1
    · iterate 3 (rw [halts_iff] at h; simp [step,jumpTaken,Src.get,alu64,Spec.set,check] at h)
      refine ⟨_,?_,?_,?_,?_,?_,?_,?_,?_,h⟩
      · rfl
      · exact exact_product _ _ check
      all_goals rfl
    · rw [halts_iff] at h; simp [step,jumpTaken,Src.get,Spec.set,check] at h
      exact False.elim (no_error_block 735 lean_farms_735 lean_farms_737 callers _ h)

private theorem from750 (r : Nat → UInt64) (sp : r 10 = 0x200003000) (callers : CallerStack fs)
    (h : Halts lean_farms.insns ⟨r,750,fs,e⟩ o) :
    ∃ u f, f.ret = 757 ∧ f.r6 = r 6 ∧ f.r7 = r 7 ∧ f.r8 = r 8 ∧ f.r10 = r 10 ∧
      u 1 = r 4 ∧ u 2 = r 2 ∧ u 3 = 0xffffffffffffffff ∧
      u 4 = 0x200002ff8 ∧ u 10 = 0x200004000 ∧ Halts lean_farms.insns ⟨u,667,f::fs,e⟩ o := by
  obtain ⟨f,g,rfl,_⟩ := callers
  iterate 7 (rw [halts_iff] at h; simp [step,Src.get,alu64,Spec.set,sp] at h)
  refine ⟨_,_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,h⟩
  all_goals first | rfl | exact sp.symm

theorem settle_fraction_args (r : Nat → UInt64) (sp : r 10 = 0x200003000) (callers : CallerStack fs)
    (h : Halts lean_farms.insns ⟨r,741,fs,e⟩ o) :
    ∃ u f, f.ret = 757 ∧ f.r6 = r 6 ∧ f.r7 = r 7 ∧ f.r8 = r 8 ∧ f.r10 = r 10 ∧
      u 1 = r 4 ∧ u 2 = deltaLo (r 2) (r 5) ∧ u 3 = 0xffffffffffffffff ∧
      u 4 = 0x200002ff8 ∧ u 10 = 0x200004000 ∧ Halts lean_farms.insns ⟨u,667,f::fs,e⟩ o := by
  by_cases le : r 5 ≤ r 2
  · iterate 2 (rw [halts_iff] at h; simp [step,Src.get,jumpTaken,alu64,le] at h)
    simp only [deltaLo,le,ite_true]
    exact from750 (Spec.set r 2 (r 2 - r 5)) sp callers h
  · iterate 8 (rw [halts_iff] at h; simp [step,Src.get,jumpTaken,alu64,Spec.set,le] at h)
    obtain ⟨u,f,rt,six,seven,eight,ten,a,b,c,d,sp',tail⟩ := from750 _ (by assumption) callers h
    exact ⟨u,f,rt,six,seven,eight,ten,a,by simpa [deltaLo,le,Spec.set] using b,c,d,sp',tail⟩

/-- Value of the high and low differences, including a borrow at scale 2^64−1. -/
theorem reward_guard (pc src : Nat) (instr : lean_farms.insns.getD pc .bad = .jmp true 0xb0 src (.reg 1) dest)
    (err : lean_farms.insns.getD (pc+1) .bad = .lddw 1 0x1800000000)
    (br : lean_farms.insns.getD (pc+1+2) .bad = .ja 772) (callers : CallerStack fs)
    (r : Nat → UInt64) (h : Halts lean_farms.insns ⟨r,pc,fs,e⟩ (.exit 0 after)) :
    r src ≤ r 1 ∧ Halts lean_farms.insns ⟨r,dest,fs,e⟩ (.exit 0 after) := by
  rw [halts_iff] at h
  by_cases pass : r src ≤ r 1
  · have yes : jumpTaken 176 (r src) (r 1) = true := decide_eq_true pass
    simp only [step,instr,Src.get,ite_true,yes] at h
    exact ⟨pass,h⟩
  · have no : jumpTaken 176 (r src) (r 1) = false := decide_eq_false pass
    simp only [step,instr,Src.get,ite_true,no,Bool.false_eq_true,ite_false] at h
    exact False.elim (no_error_block _ err br callers r h)

end FarmAudit.Guard.Staking.Settle
