import FarmAudit.StakeTransferContract
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser
/-- Enter the shared transfer helper with the unsigned Stake ABI and the actual caller frame. -/
theorem enter_transfer (k : Route) (h : Ready k s e after f last lo hi total amt due) :
    ∃ u g, g.ret = k.callPC+1 ∧ u 1 = entry s 7 ∧ u 2 = k.vector ∧ u 3 = deposit s ∧
      u 4 = stakeDecimals s ∧ u 5 = 0 ∧ u 10 = 0x200003000 ∧
      Finishes ⟨u,421,[g,f],recordImage s e (transferWrites k s last lo hi total amt due)⟩ after := by
  obtain ⟨r,a,b,c,d,z,_,_,sp,tail⟩ := h
  have ins : lean_farms.insns.getD k.callPC .bad = .call 421 := by cases k <;> simp [Route.callPC]
  have path := (Run.zero (Mach.mk r k.callPC [f] (recordImage s e (transferWrites k s last lo hi total amt due)))).snoc
    (pushCall k.callPC 421 r [f] _ ins (by change 2 < 64; decide))
  refine ⟨Spec.set r 10 (r 10+4096),callerFrame r (k.callPC+1),rfl,a,b,c,d,z,?_,finish_tail path tail⟩
  exact address_add 0x200002000 4096 0x200003000 sp rfl
end FarmAudit.Guard.Staking
