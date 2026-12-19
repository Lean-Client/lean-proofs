import FarmAudit.StakeRewardGuards
namespace FarmAudit.Guard.Staking.Settle
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

abbrev originalDue (s : SvmState) := dueAt s (entry s 0) (entry s 1) s.slot.toNat

theorem reward_work (r : Nat → UInt64) (callers : CallerStack fs)
    (lo : r 2 = l) (hi : r 3 = hWord) (stake : r 4 = amount s) (ml : r 5 = markLo s)
    (out : r 6 = 0x200001ff8) (mh : r 7 = markHi s) (old : r 8 = pending s)
    (sp : r 10 = 0x200003000) (highOk : markHi s ≤ hWord)
    (value : limbValue l hWord = sourceAccumulator s)
    (h : Halts lean_farms.insns ⟨r,716,fs,e⟩ (.exit 0 after)) :
    ∃ a g, g.ret = 757 ∧ g.r6 = 0x200001ff8 ∧ g.r10 = 0x200003000 ∧
      a 3 = scaleW ∧ a 4 = 0x200002ff8 ∧ a 10 = 0x200004000 ∧
      g.r8.toNat + (g.r7.toNat + ratio (a 1) (a 2)) = originalDue s ∧
      Halts lean_farms.insns ⟨a,667,g::fs,e⟩ (.exit 0 after) := by
  obtain ⟨can,mid,b1,b2,b3,b4,b5,br,h725⟩ := settle_borrow r callers h
  obtain ⟨u,_,prod,u2,u4,u5,u6,u8,usp,h741⟩ := settle_whole mid callers h725
  obtain ⟨a,g,gr,g6,g7,g8,gsp,a1,a2,a3,a4,asp,rest⟩ :=
    settle_fraction_args u (usp.trans (br.ten.trans sp)) callers h741
  have high : r 7 ≤ r 3 := by rw [mh,hi]; exact highOk
  have delta := delta_value (r 2) (r 3) (r 5) (r 7) high can
  refine ⟨a,g,gr,g6.trans (u6.trans (br.six.trans out)),gsp.trans (usp.trans (br.ten.trans sp)),a3,a4,asp,?_,rest⟩
  unfold ratio originalDue
  rw [g7,g8,u8,br.eight,old,prod,b1,b3,b4,a1,u4,b4,a2,u2,u5,b2,b5]
  rw [lo,hi,ml,mh] at delta
  rw [lo,hi,ml,mh,stake]
  change _ = (pending s).toNat + (amount s).toNat * (sourceAccumulator s - limbValue (markLo s) (markHi s)) / accS
  rw [← value,← delta,earned_split _ _ _ accS_pos]
  rw [accS_eq]; rfl

/-- The exact stack footprint of the inner division, before the caller's output store. -/
def Scratch (base t : SvmState) (z : UInt64) : Prop :=
  t = base.writeU64 0x200002ff8 z ∨ t = (base.writeU64 0x200003ff8 z).writeU64 0x200002ff8 z

theorem finish_reward (k : Route) (ret : f.ret = 168) (back : g.ret = k.returnPC)
    (a : Nat → UInt64) (rt : j.ret = 757) (ptr : j.r6 = 0x200001ff8) (sp : j.r10 = 0x200003000)
    (den : a 3 = scaleW) (out : a 4 = 0x200002ff8) (asp : a 10 = 0x200004000)
    (due : j.r8.toNat + (j.r7.toNat + ratio (a 1) (a 2)) = originalDue s)
    (h : Halts lean_farms.insns ⟨a,667,[j,g,f],base⟩ (.exit 0 after)) :
    ∃ z t pay u, Scratch base t z ∧ pay.toNat = originalDue s ∧
      u 0 = 0 ∧ u 6 = g.r6 ∧ u 7 = g.r7 ∧ u 8 = g.r8 ∧ u 9 = g.r9 ∧ u 10 = g.r10 ∧
      Halts lean_farms.insns ⟨u,k.returnPC,[f],t.writeU64 0x200001ff8 pay⟩ (.exit 0 after) := by
  have callers : CallerStack [g,f] := ⟨g,f,rfl,k,back,ret⟩
  obtain ⟨z,t,hz,read,shape,u,u0,u6,u7,u8,_,u10,hh⟩ := Pay.division667 a rfl den out asp h
  rw [rt] at hh
  have usp := u10.trans sp
  iterate 3 (rw [halts_iff] at hh; simp [step,Src.get,jumpTaken,alu64,load,Spec.set,u0,usp,read,u7] at hh)
  obtain ⟨test,tail⟩ := reward_guard 760 7 lean_farms_760 lean_farms_761 lean_farms_763 callers _ hh
  have sum : (z + j.r7).toNat = j.r7.toNat + z.toNat := by
    have le : j.r7 ≤ z + j.r7 := u7 ▸ test
    rw [UInt64.add_comm] at le ⊢
    exact add_guard_exact _ _ le
  rw [halts_iff] at tail; simp [step,Src.get,alu64,Spec.set,u8] at tail
  obtain ⟨test2,done_⟩ := reward_guard 765 8 lean_farms_765 lean_farms_766 lean_farms_768 callers _ tail
  let pay := (z + j.r7) + j.r8
  have exactPay : pay.toNat = originalDue s := by
    have le : j.r8 ≤ pay := u8 ▸ test2
    unfold pay at le ⊢
    rw [UInt64.add_comm _ j.r8] at le ⊢
    rw [add_guard_exact _ _ le,sum,hz]; exact due
  iterate 3 (rw [halts_iff] at done_; simp [step,Src.get,alu64,store,Spec.set,u6,ptr,back] at done_)
  exact ⟨z,t,pay,_,shape,exactPay,rfl,rfl,rfl,rfl,rfl,rfl,done_⟩

end FarmAudit.Guard.Staking.Settle
