import FarmAudit.OpenFundingCpiDecode
namespace FarmAudit.Guard.Opening.Funding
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

private theorem after_helper (r : Nat → UInt64) (a b : Frame) (t : SvmState)
    (ar : a.ret = 1907) (br : b.ret = 191)
    (h : Halts lean_farms.insns ⟨r,496,[a,b],t⟩ (.exit 0 after)) :
    r 0 = 0 ∧ ∃ u, Restored a u ∧ Finishes ⟨u,1909,[b],t⟩ after := by
  let v := set r 1 (r 0)
  have p : Run 1 ⟨r,496,[a,b],t⟩ ⟨v,497,[a,b],t⟩ := (Run.zero _).snoc (movReg _ _ _ r _ _ lean_farms_496)
  by_cases z : r 0 = 0
  · have j : Run 2 _ ⟨v,500,[a,b],t⟩ := p.snoc (by simp only [step,lean_farms_497,Src.get,(show v 1 = 0 from z)]; rfl)
    let q := set v 0 0
    have k : Run 3 _ ⟨q,501,[a,b],t⟩ := j.snoc (step_mov v _ t 500 0 _ 0 lean_farms_500 rfl)
    obtain ⟨w,pop,val,keep⟩ := pop_result 501 lean_farms_501 q a [b] t
    rw [ar] at pop
    let u := set w 1 (w 0)
    have m : Run 5 _ ⟨u,1908,[b],t⟩ := (k.snoc pop).snoc (movReg _ _ _ w _ _ lean_farms_1907)
    have go : Run 6 _ ⟨u,1909,[b],t⟩ := m.snoc (by simp only [step,lean_farms_1908,Src.get,(show u 1 = 0 from val)]; rfl)
    exact ⟨z,u,⟨keep.six,keep.seven,keep.eight,keep.nine,keep.sp⟩,halts_run (Pay.residual go h)⟩
  · have skip : jumpTaken 16 (v 1) 0 = false := beq_eq_false_iff_ne.mpr z
    have j : Run 2 _ ⟨v,498,[a,b],t⟩ := p.snoc (by simp only [step,lean_farms_497,Src.get,ite_true,skip,Bool.false_eq_true,ite_false])
    let q := set v 0 (v 1)
    have k : Run 3 _ ⟨q,499,[a,b],t⟩ := j.snoc (movReg _ _ _ v _ _ lean_farms_498)
    obtain ⟨w,pop,val,_⟩ := pop_result 499 lean_farms_499 q a [b] t
    rw [ar] at pop
    have tail := Pay.residual (k.snoc pop) h
    have nz : w 0 ≠ 0 := fun e => z (val.symm.trans e)
    repeat (rw [halts_iff] at tail; simp [step,Src.get,alu64,jumpTaken,Spec.set,nz,br] at tail)

theorem accepted (x : Tx) (r : Nat → UInt64) (a b : Frame) (regs : RegsInvokeFrame x r)
    (ar : a.ret = 1907) (br : b.ret = 191)
    (h : Finishes ⟨r,495,[a,b],x.cpiState⟩ after) :
    x.response.1 = 0 ∧ sysInvokeSignedC 0x200002ea8 0x200002f10 4 0 0 x.cpiState = .ok 0 x.afterCpi ∧
    ∃ u, Restored a u ∧ Finishes ⟨u,1909,[b],x.afterCpi⟩ after := by
  obtain ⟨_,h⟩ := h
  have h := runI_halts h
  rw [halts_iff,invoke_step x r _ regs] at h
  obtain ⟨z,tail⟩ := after_helper _ a b _ ar br h
  change x.response.1 = 0 at z
  exact ⟨z,z ▸ invoke_outcome x,tail⟩

end FarmAudit.Guard.Opening.Funding
