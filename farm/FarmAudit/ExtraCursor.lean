import FarmAudit.NextCursor

namespace FarmAudit
open Spec LeanSVM Spec.Built

/-- The short serialization for a duplicate is relevant to additional accounts. -/
theorem next_duplicate (r : Nat → UInt64) (f : Frame) (fs : List Frame) (e : SvmState)
    (dup : e.readU8 (r 1) ≠ 255) :
    ∃ m, Run 6 ⟨r,197,f :: fs,e⟩ m ∧ m.pc = f.ret ∧ m.frames = fs ∧
      m.reg 0 = nextAcc e (r 1) ∧ m.env = e ∧ m.reg 10 = f.r10 := by
  let a := set r 2 (e.readU8 (r 1 + 0)).toUInt64
  let b := set a 2 (r 1)
  let c := set b 2 (r 1 + 8)
  let v := set c 0 (c 2)
  have ne : a 2 ≠ 255 := by
    change (e.readU8 (r 1 + 0)).toUInt64 ≠ 255
    rw [UInt64.add_zero]
    exact fun h => dup ((u8_toUInt64_eq _ 255 (by decide)).mp h)
  have branch : jumpTaken 16 (a 2) 255 = false := by
    change (a 2 == 255) = false
    exact beq_eq_false_iff_ne.mpr ne
  have p1 : Run 1 ⟨r,197,f::fs,e⟩ ⟨a,198,f::fs,e⟩ :=
    (Run.zero _).snoc (by simp only [step,lean_farms_197]; rfl)
  have p2 : Run 2 _ ⟨a,199,f::fs,e⟩ := p1.snoc (by
    simp only [step,lean_farms_198,Src.get,ite_true,branch,Bool.false_eq_true,ite_false])
  have p3 : Run 3 _ ⟨b,200,f::fs,e⟩ := p2.snoc (by simp only [step,lean_farms_199]; rfl)
  have p4 : Run 4 _ ⟨c,201,f::fs,e⟩ := p3.snoc (by simp only [step,lean_farms_200]; rfl)
  have p5 : Run 5 _ ⟨v,202,f::fs,e⟩ := p4.snoc (by simp only [step,lean_farms_201]; rfl)
  let out := set (set (set (set (set v 6 f.r6) 7 f.r7) 8 f.r8) 9 f.r9) 10 f.r10
  refine ⟨⟨out,f.ret,fs,e⟩,p5.snoc (by simp only [step,lean_farms_202]; rfl),rfl,rfl,?_,rfl,rfl⟩
  change r 1 + 8 = _
  rw [nextAcc,ite_eq_right dup]

end FarmAudit
