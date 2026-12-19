import FarmAudit.AccountChecks

namespace FarmAudit
open LeanSVM Spec Spec.Built

/-- The compiled full-account branch returns the serialized next-account address. -/
theorem next_full (r : Nat → UInt64) (f : Frame) (fs : List Frame) (e : SvmState)
    (full : e.readU8 (r 1) = 255) :
    ∃ m, Run 8 ⟨r,197,f :: fs,e⟩ m ∧ m.pc = f.ret ∧ m.frames = fs ∧
      m.reg 0 = nextAcc e (r 1) ∧ m.env = e ∧ m.reg 10 = f.r10 := by
  let a := set r 2 (e.readU8 (r 1 + 0)).toUInt64
  let b := set a 2 (e.readU64 (r 1 + 80))
  let c := set b 2 (b 2 + 10343)
  let d := set c 2 (c 2 &&& 0xfffffffffffffff8)
  let u := set d 1 (r 1 + d 2)
  let v := set u 0 (u 1)
  have a2 : a 2 = 255 := by
    change (e.readU8 (r 1 + 0)).toUInt64 = 255
    rw [UInt64.add_zero,full]; rfl
  have p1 : Run 1 ⟨r,197,f::fs,e⟩ ⟨a,198,f::fs,e⟩ :=
    (Run.zero _).snoc (by simp only [step,lean_farms_197]; rfl)
  have p2 : Run 2 _ ⟨a,203,f::fs,e⟩ := p1.snoc (by simp only [step,lean_farms_198,Src.get,a2]; rfl)
  have p3 : Run 3 _ ⟨b,204,f::fs,e⟩ := p2.snoc (by simp only [step,lean_farms_203]; rfl)
  have p4 : Run 4 _ ⟨c,205,f::fs,e⟩ := p3.snoc (by simp only [step,lean_farms_204]; rfl)
  have p5 : Run 5 _ ⟨d,206,f::fs,e⟩ := p4.snoc (by simp only [step,lean_farms_205]; rfl)
  have p6 : Run 6 _ ⟨u,207,f::fs,e⟩ := p5.snoc (by simp only [step,lean_farms_206]; rfl)
  have p7 : Run 7 _ ⟨v,208,f::fs,e⟩ := p6.snoc (by simp only [step,lean_farms_207]; rfl)
  let out := set (set (set (set (set v 6 f.r6) 7 f.r7) 8 f.r8) 9 f.r9) 10 f.r10
  refine ⟨⟨out,f.ret,fs,e⟩,p7.snoc (by simp only [step,lean_farms_208]; rfl),rfl,rfl,?_,rfl,rfl⟩
  change r 1 + ((e.readU64 (r 1 + 80) + 10343) &&& 0xfffffffffffffff8) = _
  rw [nextAcc,ite_eq_left full,UInt64.add_comm (r 1)]

end FarmAudit
