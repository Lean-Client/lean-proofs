import FarmAudit.StakeRewardReturn
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser
attribute [local simp] step load store Src.get jumpTaken Spec.set

/-- The settlement subroutine has two possible scratch footprints. -/
def localWrites (k : Route) (s : SvmState) (fresh slow : Bool) (z pay : UInt64) : List StackWrite :=
  .word k.dueAddr pay :: (if fresh then [] else [.word 0x200001ff8 pay, .word 0x200002ff8 z] ++
    (if slow then [.word 0x200003ff8 z] else [])) ++ [.word k.amountAddr (previousAmount s fresh)]

theorem caller_join {t : SvmState} {pay : UInt64} (k : Route) (r : Nat → UInt64) (w : WindowRegs s r) (rc : r 0 = 0)
    (h : Halts lean_farms.insns ⟨r,k.returnPC,[f],t.writeU64 0x200001ff8 pay⟩ (.exit 0 after)) :
    ∃ u, WindowRegs s u ∧ Finishes ⟨u,k.joinPC,[f],(t.writeU64 0x200001ff8 pay).writeU64 k.dueAddr pay⟩ after := by
  have sp := w.stack
  have read := Kit.readU64_writeU64_same t 0x200001ff8 pay
  cases k <;> simp only [Route.returnPC] at h
  all_goals
    iterate 3 (rw [halts_iff] at h; simp [sp,rc,read] at h)
    refine ⟨_,?_,halts_run h⟩
    exact ⟨w.farm,w.position,w.user,w.amount,w.stack⟩

theorem join_position (k : Route) (ret : f.ret = 168)
    (v : limbValue lo hi = sourceAccumulator s) (work : PositionWork k s base after fresh f lo hi) :
    ∃ pay z slow u, pay.toNat = (if fresh then 0 else Settle.originalDue s) ∧ WindowRegs s u ∧
      Finishes ⟨u,k.joinPC,[f],image base (localWrites k s fresh slow z pay)⟩ after := by
  cases fresh
  · obtain ⟨r,g,back,g6,g7,g8,g9,g10,r2,r3,r4,r5,r6,r7,r8,r10,high,_,run⟩ := work
    have callers : Settle.CallerStack [g,f] := ⟨g,f,rfl,k,back,ret⟩
    obtain ⟨a,j,jr,j6,j10,a3,a4,a10,due,h⟩ :=
      Settle.reward_work r callers r2 r3 r4 r5 r6 r7 r8 r10 high v (runI_halts run)
    obtain ⟨z,t,p,u,shape,paid,u0,u6,u7,u8,u9,u10,rest⟩ :=
      Settle.finish_reward k ret back a jr j6 j10 a3 a4 a10 due h
    obtain ⟨q,w,tail⟩ := caller_join k u ⟨u6.trans g6,u7.trans g7,u8.trans g8,u9.trans g9,u10.trans g10⟩ u0 rest
    rcases shape with rfl | rfl
    · exact ⟨p,z,false,q,paid,w,tail⟩
    · exact ⟨p,z,true,q,paid,w,tail⟩
  · obtain ⟨u,w,rest⟩ := work
    exact ⟨0,0,false,u,rfl,w,rest⟩

end FarmAudit.Guard.Staking
