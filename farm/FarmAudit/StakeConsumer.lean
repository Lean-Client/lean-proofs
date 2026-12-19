import FarmAudit.StakeWrites
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

/-- State the decrement over the natural numbers as well as in executable UInt64 arithmetic. -/
theorem exit_stake_accounting (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) (inv : LeanFarms.Inv pid c) :
    ∃ n m, Run n (start lean_farms s) m ∧ m.pc = 552 ∧ m.frames.map Frame.ret = [126] ∧
      m.env.readU64 (stakeAddr s) = 0 ∧ m.reg 3 = s.readU64 (stakeAddr s) ∧
      (m.env.readU64 (totalAddr s)).toNat + (m.reg 3).toNat = (s.readU64 (totalAddr s)).toNat := by
  obtain ⟨n,m,path,pc,out⟩ := start_after_stake_writes machine loads call inv
  have le := amount_le_total machine loads call inv (e := s) (fun _ _ => rfl)
  change s.readU64 (stakeAddr s) ≤ s.readU64 (totalAddr s) at le
  refine ⟨n,m,path,pc,out.caller,out.stakeZero,out.amount,?_⟩
  rw [out.total,out.amount,UInt64.toNat_sub_of_le _ _ le]
  exact Nat.sub_add_cancel (UInt64.le_iff_toNat_le.mp le)
end FarmAudit
