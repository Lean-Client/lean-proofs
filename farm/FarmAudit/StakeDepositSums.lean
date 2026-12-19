import FarmAudit.StakeSettlementJoin
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser
attribute [local simp] step Src.get alu64 jumpTaken load store Spec.set

abbrev deposit (s : SvmState) := s.readU64 (dataPtr s+1)
abbrev settled (k : Route) (s e : SvmState) (fresh slow : Bool) (z v p : UInt64) :=
  image (k.memory s e fresh z) (localWrites k s fresh slow v p)

theorem settlement_balances (k : Route) (s e : SvmState) (fresh slow : Bool) (z v p : UInt64) :
    (settled k s e fresh slow z v p).readU64 k.amountAddr = previousAmount s fresh ∧
    (settled k s e fresh slow z v p).readU64 0x200001f60 = farmTotal s := by
  have base : (k.memory s e fresh z).readU64 0x200001f60 = farmTotal s := by
    rw [memory_image]; apply image_word
    cases k <;> by_cases h : remWord s = 0 <;> simp only [Route.writes,h,ite_true,ite_false] <;> rfl
  constructor
  · apply image_word
    cases k <;> cases fresh <;> cases slow <;> rfl
  · refine (image_word _ _ _ (v := (k.memory s e fresh z).readU64 0x200001f60) ?_).trans base
    cases k <;> cases fresh <;> cases slow <;> rfl

theorem deposit_guard (pc dst : Nat) (instr : lean_farms.insns.getD pc .bad = .jmp true 0x20 0 (.reg dst) 1674)
    (r : Nat → UInt64) (ret : f.ret = 168) (h : Halts lean_farms.insns ⟨r,pc,[f],e⟩ (.exit 0 after)) :
    r 0 ≤ r dst ∧ Halts lean_farms.insns ⟨r,pc+1,[f],e⟩ (.exit 0 after) := by
  rw [halts_iff] at h
  by_cases gt : r 0 > r dst
  · have test : jumpTaken 32 (r 0) (r dst) = true := decide_eq_true gt
    simp only [step,instr,Src.get,ite_true,test] at h
    exact False.elim (overflow_fails ret h)
  · have test : jumpTaken 32 (r 0) (r dst) = false := decide_eq_false gt
    simp only [step,instr,Src.get,ite_true,test,Bool.false_eq_true,ite_false] at h
    exact ⟨UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_gt (fun n => gt (UInt64.lt_iff_toNat_lt.mpr n))),h⟩

theorem check_deposits (k : Route) (r : Nat → UInt64) (ret : f.ret = 168) (w : WindowRegs s r)
    (am : e.readU64 k.amountAddr = old) (tot : e.readU64 0x200001f60 = total)
    (h : Halts lean_farms.insns ⟨r,k.joinPC,[f],e⟩ (.exit 0 after)) :
    ∃ u, WindowRegs s u ∧ u 2 = old + deposit s ∧ u 3 = total + deposit s ∧
      (u 2).toNat = old.toNat + (deposit s).toNat ∧ (u 3).toNat = total.toNat + (deposit s).toNat ∧
      Finishes ⟨u,k.joinPC+8,[f],e⟩ after := by
  have sp := w.stack
  have amt := w.amount
  cases k <;> simp only [Route.amountAddr] at am <;> simp only [Route.joinPC] at h
  all_goals
    iterate 3 (rw [halts_iff] at h; simp [sp,amt,am] at h)
    obtain ⟨test,tail⟩ := deposit_guard _ 2 (by simp) _ ret h
    iterate 3 (rw [halts_iff] at tail; simp [sp,amt,tot] at tail)
    obtain ⟨test2,done_⟩ := deposit_guard _ 3 (by simp) _ ret tail
    refine ⟨_,?_,rfl,rfl,add_guard_exact _ _ test,add_guard_exact _ _ test2,halts_run done_⟩
    exact ⟨w.farm,w.position,w.user,w.amount,w.stack⟩

end FarmAudit.Guard.Staking
