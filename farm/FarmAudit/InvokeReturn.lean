import FarmAudit.InvokeReach
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

abbrev ExitPacket.response (x : ExitPacket) := x.cpiState.cpiHandler x.cpiState.mem x.invocation

def ExitPacket.afterCpi (x : ExitPacket) : SvmState :=
  if x.response.1 = 0 then
    { x.cpiState with mem := fun a => if cpiAddrWritable x.response.2 x.invocation.infos a then x.response.2 a else x.cpiState.mem a }
  else x.cpiState

theorem invoke_outcome (x : ExitPacket) :
    sysInvokeSignedC 0x200002ea8 0x200002f10 4 0x200001ff0 1 x.cpiState =
      .ok x.response.1 x.afterCpi := by
  change (if x.response.1 != 0 then _ else _) = _
  by_cases ok : x.response.1 = 0
  · simp [ok,ExitPacket.afterCpi] <;> rfl
  · simp [ok,ExitPacket.afterCpi] <;> rfl

private theorem invoke_step (x : ExitPacket) (r : Nat → UInt64) (fs : List Frame) (regs : RegsInvokeFrame x r) :
    step lean_farms.insns ⟨r,495,fs,x.cpiState⟩ = .running ⟨set r 0 x.response.1,496,fs,x.afterCpi⟩ := by
  have call : syscall 0xa22b9c85 r x.cpiState = some (x.response.1,x.afterCpi) := by
    change (match sysInvokeSignedC (r 1) (r 2) (r 3) (r 4) (r 5) x.cpiState with
      | .ok v t => some (v,t) | .err _ _ => none) = _
    rw [regs.r1,regs.r2,regs.r3,regs.r4,regs.r5,invoke_outcome]
  simp only [step,lean_farms_495,call]

private theorem unwind_exit (r : Nat → UInt64) (a b : Frame) (t : SvmState)
    (aRet : a.ret = 583) (bRet : b.ret = 126) :
    ∃ u, Run 5 ⟨r,496,[a,b],t⟩ ⟨u,126,[],t⟩ ∧ u 0 = r 0 := by
  let v := set r 1 (r 0)
  have p : Run 1 ⟨r,496,[a,b],t⟩ ⟨v,497,[a,b],t⟩ := (Run.zero _).snoc (movReg 496 1 0 r _ _ lean_farms_496)
  have inner : ∃ w, Run 4 ⟨r,496,[a,b],t⟩ ⟨w,583,[b],t⟩ ∧ w 0 = r 0 := by
    by_cases zero : r 0 = 0
    · have z : v 1 = 0 := zero
      have j : Run 2 _ ⟨v,500,[a,b],t⟩ := p.snoc (by simp only [step,lean_farms_497,Src.get,z]; rfl)
      let q := set v 0 0
      have m : Run 3 _ ⟨q,501,[a,b],t⟩ := j.snoc (step_mov v _ t 500 0 _ 0 lean_farms_500 rfl)
      obtain ⟨w,pop,val,_⟩ := pop_result 501 lean_farms_501 q a [b] t
      rw [aRet] at pop
      exact ⟨w,m.snoc pop,val.trans zero.symm⟩
    · have skip : jumpTaken 16 (v 1) 0 = false := beq_eq_false_iff_ne.mpr zero
      have j : Run 2 _ ⟨v,498,[a,b],t⟩ := p.snoc (by simp only [step,lean_farms_497,Src.get,ite_true,skip,Bool.false_eq_true,ite_false])
      let q := set v 0 (v 1)
      have m : Run 3 _ ⟨q,499,[a,b],t⟩ := j.snoc (movReg 498 0 1 v _ _ lean_farms_498)
      obtain ⟨w,pop,val,_⟩ := pop_result 499 lean_farms_499 q a [b] t
      rw [aRet] at pop
      exact ⟨w,m.snoc pop,val⟩
  obtain ⟨w,m,val⟩ := inner
  obtain ⟨u,pop,keep,_⟩ := pop_result 583 lean_farms_583 w b [] t
  rw [bRet] at pop
  exact ⟨u,m.snoc pop,keep.trans val⟩

theorem invoke_to_exit (x : ExitPacket) (r : Nat → UInt64) (fs : List Frame)
    (regs : RegsInvokeFrame x r) (stack : fs.map Frame.ret = [583,126]) :
    run lean_farms 7 ⟨r,495,fs,x.cpiState⟩ = some (.exit x.response.1 x.afterCpi) := by
  obtain ⟨a,b,eq,ar,br⟩ : ∃ a b, fs = [a,b] ∧ a.ret = 583 ∧ b.ret = 126 := by
    cases fs with
    | nil => simp at stack
    | cons a rest =>
      cases rest with
      | nil => simp at stack
      | cons b tail =>
        simp at stack
        obtain ⟨ar,br,ht⟩ := stack
        subst tail
        exact ⟨a,b,rfl,ar,br⟩
  subst fs
  let z := set r 0 x.response.1
  have j : Run 1 ⟨r,495,[a,b],x.cpiState⟩ ⟨z,496,[a,b],x.afterCpi⟩ := (Run.zero _).snoc (invoke_step x r [a,b] regs)
  obtain ⟨u,m,out⟩ := unwind_exit z a b x.afterCpi ar br
  have tail := run_prefix (run_append j m) 1
  rw [show (7 : Nat) = 1 + 5 + 1 by decide,tail]
  change u 0 = x.response.1 at out
  simp only [run,runI,step,lean_farms_126,out]

theorem exit_response (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) (inv : LeanFarms.Inv pid c) :
    ∃ n e, let x : ExitPacket := ⟨s,e⟩
      SavedPacket x ∧ e.readU64 (stakeAddr s) = 0 ∧
      e.readU64 (totalAddr s) = s.readU64 (totalAddr s) - s.readU64 (stakeAddr s) ∧
      run lean_farms n (start lean_farms s) = some (.exit x.response.1 x.afterCpi) := by
  obtain ⟨n,e,r,fs,path,stack,saved,regs,zero,total⟩ := start_to_invoke machine loads call inv
  exact ⟨n+7,e,saved,zero,total,(run_prefix path 7).trans (invoke_to_exit _ r fs regs stack)⟩
end FarmAudit
