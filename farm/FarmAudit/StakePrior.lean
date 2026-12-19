import FarmAudit.StakePaidRecords
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

theorem scheduled_last (s : SvmState) : Pay.bookedSlot s = (accrued s (entry s 0) s.slot.toNat).1 := by
  unfold Pay.bookedSlot accrued
  rw [effective_nat]
  exact (accrueSpec_last ..).symm

theorem prior_fields (state : PositionAccount pid s c fresh) (ld : Loads c s) (fi : Full s 1) :
    let a := chainAccount s c 1
    (previousAmount s fresh).toNat = (priorOf a).1 ∧
    (if fresh then 0 else Settle.originalDue s) =
      (priorOf a).2.2 + earnedSpec (priorOf a).1 (priorOf a).2.1 (sourceAccumulator s) accS := by
  obtain ⟨_,_,_,size,pos⟩ := state
  have len : (s.readU64 (entry s 1+80)).toNat = 104 := by rw [← ld_len ld fi,size]; rfl
  have read (o : UInt64) (bound : o.toNat+8 ≤ 104) :
      (chainAccount s c 1).u64 o = s.readU64 (entry s 1+(88+o)) := by
    rw [chainAccount,ld_u64 ld fi o (by rw [len]; exact bound),UInt64.add_assoc]
  cases fresh
  · obtain ⟨old,_,_⟩ := pos
    have ne : (chainAccount s c 1).u64 0 ≠ 0 := by rw [show (chainAccount s c 1).u64 0 = posMagic from old.2.2.1]; decide
    simp only [priorOf,ne,ite_false,Bool.false_eq_true,previousAmount]
    unfold markN
    rw [read 72 (by decide),read 80 (by decide),read 88 (by decide),read 96 (by decide)]
    exact ⟨rfl,rfl⟩
  · obtain ⟨zero,_⟩ := pos
    change (chainAccount s c 1).u64 0 = 0 at zero
    simp [priorOf,zero,previousAmount,earnedSpec]

end FarmAudit.Guard.Staking
