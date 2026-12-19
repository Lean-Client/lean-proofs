import FarmAudit.StakeTokenCpiDecode
namespace FarmAudit.Guard.Staking.Token
open LeanSVM Spec Spec.Built FarmSafety

abbrev Tx.response (x : Tx) := x.cpiState.cpiHandler x.cpiState.mem x.invocation

def Tx.afterCpi (x : Tx) : SvmState :=
  if x.response.1 = 0 then
    { x.cpiState with mem := fun a => if cpiAddrWritable x.response.2 x.invocation.infos a then x.response.2 a else x.cpiState.mem a }
  else x.cpiState

theorem invoke_outcome (x : Tx) :
    sysInvokeSignedC 0x200002ea8 0x200002f10 4 0 0 x.cpiState =
      .ok x.response.1 x.afterCpi := by
  change (if x.response.1 != 0 then _ else _) = _
  by_cases ok : x.response.1 = 0
  · simp [ok,Tx.afterCpi] <;> rfl
  · simp [ok,Tx.afterCpi] <;> rfl

private theorem invoke_step (x : Tx) (r : Nat → UInt64) (fs : List Frame) (regs : RegsInvokeFrame x r) :
    step lean_farms.insns ⟨r,495,fs,x.cpiState⟩ = .running ⟨set r 0 x.response.1,496,fs,x.afterCpi⟩ := by
  have call : syscall 0xa22b9c85 r x.cpiState = some (x.response.1,x.afterCpi) := by
    change (match sysInvokeSignedC (r 1) (r 2) (r 3) (r 4) (r 5) x.cpiState with
      | .ok v t => some (v,t) | .err _ _ => none) = _
    rw [regs.r1,regs.r2,regs.r3,regs.r4,regs.r5,invoke_outcome]
  simp only [step,lean_farms_495,call]

private theorem unwind_exit (x : Tx) (r : Nat → UInt64) (a b : Frame) (t : SvmState)
    (aRet : a.ret = (x.route.callPC+1)) (bRet : b.ret = 168) :
    ∃ u, Run 5 ⟨r,496,[a,b],t⟩ ⟨u,168,[],t⟩ ∧ u 0 = r 0 := by
  let v := set r 1 (r 0)
  have p : Run 1 ⟨r,496,[a,b],t⟩ ⟨v,497,[a,b],t⟩ := (Run.zero _).snoc (movReg 496 1 0 r _ _ lean_farms_496)
  have inner : ∃ w, Run 4 ⟨r,496,[a,b],t⟩ ⟨w,(x.route.callPC+1),[b],t⟩ ∧ w 0 = r 0 := by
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
  obtain ⟨u,pop,keep,_⟩ := pop_result (x.route.callPC+1) (by cases eq : x.route <;> simp [Route.callPC]) w b [] t
  rw [bRet] at pop
  exact ⟨u,m.snoc pop,keep.trans val⟩

theorem invoke_success (x : Tx) (r : Nat → UInt64) (fs : List Frame)
    (regs : RegsInvokeFrame x r) (stack : fs.map Frame.ret = [(x.route.callPC+1),168])
    (h : Halts lean_farms.insns ⟨r,495,fs,x.cpiState⟩ (.exit 0 after)) :
    x.response.1 = 0 ∧ x.afterCpi = after ∧
    sysInvokeSignedC 0x200002ea8 0x200002f10 4 0 0 x.cpiState = .ok 0 after := by
  obtain ⟨a,b,eq,ar,br⟩ : ∃ a b, fs = [a,b] ∧ a.ret = (x.route.callPC+1) ∧ b.ret = 168 := by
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
  have step1 := invoke_step x r [a,b] regs
  rw [halts_iff,step1] at h
  obtain ⟨u,m,out⟩ := unwind_exit x z a b x.afterCpi ar br
  have end_ := Pay.residual m h
  rw [halts_iff] at end_
  simp only [step,lean_farms_168] at end_
  have ret := Out.exit.inj end_
  have ok := out.symm.trans ret.1
  exact ⟨ok,ret.2,by have z0 : x.response.1 = 0 := ok; simpa only [z0,ret.2] using invoke_outcome x⟩
end FarmAudit.Guard.Staking.Token
