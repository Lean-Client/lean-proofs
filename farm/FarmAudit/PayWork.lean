import FarmAudit.PayDivision
namespace FarmAudit.Guard.Pay
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

def DueWork (s after : SvmState) : Prop :=
  ∃ r f fs e, (∃ k g lo hi, fs = k::[g] ∧ Caller s k.ret lo hi k e ∧ limbValue lo hi = sourceAccumulator s) ∧ InputAgrees s e ∧ e.cpiHandler = s.cpiHandler ∧ f.ret = 757 ∧ CallerStack fs ∧ r 1 = amount s ∧ r 3 = 0xffffffffffffffff ∧
    r 4 = 0x200002ff8 ∧ r 10 = 0x200004000 ∧ f.r10 = 0x200003000 ∧
    (∀ k, fs.head?.map Frame.ret = some k → f.r6 = settleOutput k) ∧
    f.r8.toNat + (f.r7.toNat + (r 1).toNat * (r 2).toNat / accS) =
      dueAt s (entry s 0) (entry s 1) s.slot.toNat ∧
    Halts lean_farms.insns ⟨r,667,f::fs,e⟩ (.exit 0 after)

theorem due_work_from_entry (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 2)
    (ok : (ofBuild lean_farms).run s after) : DueWork s after := by
  obtain ⟨ret,lo,hi,member,value,⟨r,f,fs,e,rt,stack,ptr,l,w,dest,sp,ag,handler,caller,hh⟩⟩ := settlement_context hm ld tag ok
  obtain ⟨full,rest⟩ := classify_success s hm.laid ok
  have region : InRegion (entry s 1) := (hm.laid.2 _ (Nat.le_of_lt (full 1 (by decide)).1)).1
  have callers : CallerStack (f::fs) := by
    cases fs with
    | nil => cases stack
    | cons g gs =>
      obtain ⟨gr,end_⟩ := List.cons.inj stack
      obtain rfl := List.map_eq_nil_iff.mp end_
      exact ⟨f,g,rfl,rt ▸ member,gr⟩
  obtain ⟨v,v2,v3,v4,v5,v6,v7,v8,vsp,h712⟩ := settle_load r region ag ptr l w hh
  obtain ⟨ble,can,mid,b1,b2,b3,b4,b5,br,h725⟩ := settle_borrow v callers h712
  obtain ⟨u,_,prod,u2,u4,u5,u6,u8,usp,h741⟩ := settle_whole mid callers h725
  obtain ⟨a,g,gr,g6,g7,g8,gsp,a1,a2,a3,a4,asp,h667⟩ := settle_fraction_args u (usp.trans (br.ten.trans (vsp.trans sp))) callers h741
  have delta := delta_value (v 2) (v 3) (v 5) (v 7) ble can
  refine ⟨a,g,_,e,?_,ag,handler,gr,callers,a1.trans (u4.trans (b4.trans v4)),a3,a4,asp,gsp.trans (usp.trans (br.ten.trans (vsp.trans sp))),?_,?_,h667⟩
  · cases fs with
    | nil => cases stack
    | cons last rem =>
      obtain ⟨_,em⟩ := List.cons.inj stack
      obtain rfl := List.map_eq_nil_iff.mp em
      exact ⟨f,last,lo,hi,rfl,rt ▸ caller,value⟩
  · intro k hk
    change some f.ret = some k at hk
    rw [← Option.some.inj hk,rt,g6,u6,br.six,v6,dest]
  rw [g7,g8,u8,br.eight,v8,prod,b1,b3,b4,a1,u4,b4,a2,u2,u5,b2,b5]
  rw [v2,v3,v5,v7] at delta
  rw [v2,v3,v5,v7,v4]
  unfold dueAt earnedSpec
  change _ = (pending s).toNat + (amount s).toNat * (sourceAccumulator s - limbValue (markLo s) (markHi s)) / accS
  rw [← value,← delta,earned_split _ _ _ accS_pos]
end FarmAudit.Guard.Pay
