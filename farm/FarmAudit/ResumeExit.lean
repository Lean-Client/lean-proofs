import FarmAudit.CheckFrame
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

/-- Facts needed after a nested call, about a *single reachable state*. -/
def ExitReady (s : SvmState) (m : Mach) : Prop :=
  m.frames.map Frame.ret = [126] ∧ InputAgrees s m.env ∧
    ExitLocals s m.env (m.reg 6) (m.reg 7) (m.reg 8) (m.reg 9) (m.reg 10)

theorem resume_exit (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) :
    ∃ n m, Run n (start lean_farms s) m ∧ m.pc = 518 ∧ m.reg 0 = 0 ∧ ExitReady s m := by
  obtain ⟨_,⟨r,pc,fs,e⟩,path,atHandler,stack,args,agree⟩ := start_with_arguments call machine.laid
  change pc = 502 at atHandler
  subst pc
  obtain ⟨u,t,f,body,ret,locals,abi,h⟩ := enter_farm_frame args agree stack
  have saved : (f::fs).map Frame.ret = [518,126] := by simp only [List.map_cons,ret,stack]
  obtain ⟨v,g,inner,gret,g6,left,right⟩ := enter_compare_frame abi h saved call
  have eq : Kit.key t (v 1) = Kit.key t (v 2) := by
    rw [left,right]; exact owner_keys machine call loads call.pos.2.2.2.2.1 h
  obtain ⟨⟨a,k,gs,b⟩,cmp,back,frames,env,yes,six,_,_,_,_⟩ := compare_equal v t g (f::fs) eq
  change gs = f::fs at frames
  change b = t at env
  subst gs b
  change k = g.ret at back
  rw [back,gret] at cmp
  have a6 : a 6 = entry s 0 := six.trans g6
  obtain ⟨len,magic⟩ := loaded_header call loads h
  obtain ⟨m,finish,returned,restored,mem,zero,h6,h7,h8,h9,sp⟩ := finish_check_frame a t f fs yes
    (by rw [a6]; exact len) (by rw [a6]; exact magic)
  refine ⟨_,m,run_append (run_append (run_append (run_append path body) inner) cmp) finish,
    returned.trans ret,zero,restored ▸ stack,mem ▸ h,?_⟩
  rw [mem,h6,h7,h8,h9,sp]; exact locals

end FarmAudit
