import FarmAudit.StakeFractionCall
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser
attribute [local simp] step Src.get alu64 jumpTaken load store Spec.set

abbrev savedFraction (s e : SvmState) (fresh : Bool) (z : UInt64) :=
  (fractionResult s e fresh z).writeU64 0x200001f20 z
abbrev savedHigh (s e : SvmState) (fresh : Bool) (z : UInt64) :=
  (savedFraction s e fresh z).writeU64 0x200001f38 (highWord s)
abbrev combined (s e : SvmState) (fresh : Bool) (z : UInt64) :=
  (savedHigh s e fresh z).writeU64 0x200001f28 (room s)

theorem checked_add (pc : Nat) (instr : lean_farms.insns.getD pc .bad = .jmp true 0x20 0 (.reg 5) 1674)
    (r : Nat → UInt64) (ret : f.ret = 168) (h : Halts lean_farms.insns ⟨r,pc,[f],e⟩ (.exit 0 after)) :
    r 0 ≤ r 5 ∧ Halts lean_farms.insns ⟨r,pc+1,[f],e⟩ (.exit 0 after) := by
  rw [halts_iff] at h
  by_cases gt : r 0 > r 5
  · have test : jumpTaken 32 (r 0) (r 5) = true := decide_eq_true gt
    simp only [step,instr,Src.get,ite_true,test] at h
    exact False.elim (overflow_fails ret h)
  · have test : jumpTaken 32 (r 0) (r 5) = false := decide_eq_false gt
    simp only [step,instr,Src.get,ite_true,test,Bool.false_eq_true,ite_false] at h
    exact ⟨UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_gt (fun n => gt (UInt64.lt_iff_toNat_lt.mpr n))),h⟩

theorem pre_sum_word (s e : SvmState) (fresh : Bool) (z a : UInt64)
    (far0 : Far a 8 0x200001f20 8) (far1 : Far a 8 0x200001ff8 8)
    (far2 : Far a 8 0x200002ff8 8) (far3 : Far a 8 0x200001f28 8) (far4 : Far a 8 0x200001f30 8) :
    (savedFraction s e fresh z).readU64 a = (withFields s e fresh).readU64 a :=
  (r64_w64_far far0).trans ((fraction_away s e fresh z a far1 far2).trans ((r64_w64_far far3).trans (r64_w64_far far4)))

theorem quotient (r : Nat → UInt64) (w : WindowRegs s r) (rc : r 0 = 0) (nz : farmTotal s ≠ 0)
    (h : Halts lean_farms.insns ⟨r,1322,[f],fractionResult s e fresh z⟩ o) :
    ∃ u, WindowRegs s u ∧ u 1 = whole s ∧ Halts lean_farms.insns ⟨u,1333,[f],savedFraction s e fresh z⟩ o := by
  have sp := w.stack
  have tot := (pre_sum_word s e fresh z 0x200001f38 (by unfold Far; decide) (by unfold Far; decide)
    (by unfold Far; decide) (by unfold Far; decide) (by unfold Far; decide)).trans (image_word _ _ (savedWrites s) rfl)
  have em : (savedFraction s e fresh z).readU64 0x200001f28 = emissionWord s :=
    (r64_w64_far (by unfold Far; decide : Far 0x200001f28 8 0x200001f20 8)).trans
      ((fraction_away s e fresh z _ (by unfold Far; decide) (by unfold Far; decide)).trans (Kit.readU64_writeU64_same ..))
  iterate 4 (rw [halts_iff] at h; simp [rc,sp,fraction_read] at h)
  change Halts _ ⟨_,1326,[f],savedFraction s e fresh z⟩ _ at h
  iterate 6 (rw [halts_iff] at h; simp [sp,tot,nz,em] at h)
  refine ⟨_,?_,rfl,h⟩
  exact ⟨w.farm,w.position,w.user,w.amount,w.stack⟩

theorem combine (r : Nat → UInt64) (w : WindowRegs s r) (ret : f.ret = 168) (q : r 1 = whole s)
    (h : Halts lean_farms.insns ⟨r,1333,[f],savedFraction s e fresh z⟩ (.exit 0 after)) :
    (highWord s).toNat = (oldHi s).toNat + (whole s).toNat ∧
    ∃ u, WindowRegs s u ∧ u 0 = room s ∧ u 5 = z ∧
      Halts lean_farms.insns ⟨u,1344,[f],combined s e fresh z⟩ (.exit 0 after) := by
  have sp := w.stack
  have hi := (pre_sum_word s e fresh z 0x200001f40 (by unfold Far; decide) (by unfold Far; decide)
    (by unfold Far; decide) (by unfold Far; decide) (by unfold Far; decide)).trans (image_word _ _ (savedWrites s) (v := oldHi s) rfl)
  have lo := (pre_sum_word s e fresh z 0x200001f48 (by unfold Far; decide) (by unfold Far; decide)
    (by unfold Far; decide) (by unfold Far; decide) (by unfold Far; decide)).trans (image_word _ _ (savedWrites s) (v := oldLo s) rfl)
  have sum : (savedHigh s e fresh z).readU64 0x200001f38 = highWord s := Kit.readU64_writeU64_same ..
  have hi' : (savedHigh s e fresh z).readU64 0x200001f40 = oldHi s := (r64_w64_far (by unfold Far; decide)).trans hi
  have lo' : (savedHigh s e fresh z).readU64 0x200001f48 = oldLo s := (r64_w64_far (by unfold Far; decide)).trans lo
  have frac : (combined s e fresh z).readU64 0x200001f20 = z :=
    (r64_w64_far (by unfold Far; decide : Far 0x200001f20 8 0x200001f28 8)).trans
      ((r64_w64_far (by unfold Far; decide : Far 0x200001f20 8 0x200001f38 8)).trans (Kit.readU64_writeU64_same ..))
  iterate 3 (rw [halts_iff] at h; simp [sp,hi,q] at h)
  change Halts _ ⟨_,1336,[f],savedHigh s e fresh z⟩ _ at h
  iterate 2 (rw [halts_iff] at h; simp [sp,hi',sum] at h)
  obtain ⟨bd,tail⟩ := checked_add 1338 lean_farms_1338 _ ret h
  have ex := add_guard_exact (oldHi s) (whole s) bd
  change Halts _ ⟨_,1339,[f],savedHigh s e fresh z⟩ _ at tail
  iterate 4 (rw [halts_iff] at tail; simp [sp,lo'] at tail)
  change Halts _ ⟨_,1343,[f],combined s e fresh z⟩ _ at tail
  rw [halts_iff] at tail; simp [sp,frac] at tail
  refine ⟨ex,_,?_,rfl,rfl,tail⟩
  exact ⟨w.farm,w.position,w.user,w.amount,w.stack⟩

end FarmAudit.Guard.Staking
