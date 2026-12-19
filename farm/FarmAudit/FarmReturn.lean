import FarmAudit.HeaderCheck
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety
/-- On the standard loaded invocation, checkFarm returns success to the caller in Exit. -/
theorem start_after_check_farm (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) :
    ∃ n m, Run n (start lean_farms s) m ∧ m.pc = 518 ∧ m.frames.map Frame.ret = [126] ∧
      m.reg 0 = 0 ∧ InputAgrees s m.env ∧
      ∀ fuel, run lean_farms (n+fuel) (start lean_farms s) = run lean_farms fuel m := by
  obtain ⟨_,⟨r,pc,frames,e⟩,path,atCompare,stack,left,right,savedFarm,agree,_⟩ := start_to_owner_compare machine call
  change pc = 209 at atCompare
  subst pc
  cases frames with
  | nil => have hd := congrArg List.length stack; simp at hd
  | cons f rest =>
    cases rest with
    | nil => have hd := congrArg List.length stack; simp at hd
    | cons parent fs =>
      change f.ret :: parent.ret :: fs.map Frame.ret = [244,518,126] at stack
      obtain ⟨hret,par,tail⟩ := (by simpa only [List.cons.injEq] using stack :
        f.ret = 244 ∧ parent.ret = 518 ∧ fs.map Frame.ret = [126])
      have rf : f.r6 = entry s 0 := Option.some.inj savedFarm
      change r 1 = entry s LeanFarms.adapter.xFarm + 40 at left
      change r 2 = dataPtr s + dataLen s at right
      have eq : Kit.key e (r 1) = Kit.key e (r 2) := by
        rw [left,right]
        exact owner_keys machine call loads call.pos.2.2.2.2.1 agree
      obtain ⟨⟨u,k,gs,t⟩,cmp,back,frames,env,yes,six,_,_,_,_⟩ := compare_equal r e f (parent::fs) eq
      change k = f.ret at back
      change gs = parent::fs at frames
      change t = e at env
      subst gs t
      rw [back,hret] at cmp
      obtain ⟨len,magic⟩ := loaded_header call loads agree
      have u6 : u 6 = entry s 0 := six.trans rf
      obtain ⟨v,finish,returned,restored,mem,zero⟩ := finish_check u e parent fs yes
        (by rw [u6]; exact len) (by rw [u6]; exact magic)
      have full := run_append (run_append path cmp) finish
      exact ⟨_,v,full,returned.trans par,restored ▸ tail,zero,mem ▸ agree,run_prefix full⟩

end FarmAudit
