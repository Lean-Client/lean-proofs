import FarmAudit.HeaderFields
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety
private theorem magicLoad (r : Nat → UInt64) (e : SvmState) (fs : List Frame) :
    step lean_farms.insns ⟨r,252,fs,e⟩ =
      .running ⟨set r 5 0x3130304d5241464c,254,fs,e⟩ := by
  simp only [step,lean_farms_252]

private theorem checkRet (r : Nat → UInt64) (e : SvmState) (f : Frame) (fs : List Frame) :
    step lean_farms.insns ⟨r,259,f::fs,e⟩ =
      .running ⟨set (set (set (set (set r 6 f.r6) 7 f.r7) 8 f.r8) 9 f.r9) 10 f.r10,f.ret,fs,e⟩ := by
  simp only [step,lean_farms_259]

theorem finish_check (r : Nat → UInt64) (e : SvmState) (f : Frame) (fs : List Frame)
    (one : r 0 = 1) (len : e.readU64 (r 6 + 80) = 152)
    (magic : e.readU64 (r 6 + 88) = 0x3130304d5241464c) :
    ∃ m, Run 9 ⟨r,244,f::fs,e⟩ m ∧ m.pc = f.ret ∧ m.frames = fs ∧ m.env = e ∧ m.reg 0 = 0 := by
  let a := set r 1 (r 0)
  have p1 : Run 1 ⟨r,244,f::fs,e⟩ ⟨a,245,f::fs,e⟩ :=
    (Run.zero _).snoc (movReg 244 1 0 _ _ _ lean_farms_244)
  have a1 : a 1 = 1 := one
  have p2 : Run 2 _ ⟨a,246,f::fs,e⟩ := p1.snoc (by simp only [step,lean_farms_245,Src.get,a1]; rfl)
  let b := set a 1 152
  have p3 : Run 3 _ ⟨b,247,f::fs,e⟩ := p2.snoc (loadWord 246 1 6 80 _ 152 _ _ _ lean_farms_246 rfl len)
  have b1 : b 1 = 152 := rfl
  have p4 : Run 4 _ ⟨b,251,f::fs,e⟩ := p3.snoc (by simp only [step,lean_farms_247,Src.get,b1]; rfl)
  let u := set b 1 0x3130304d5241464c
  have p5 : Run 5 _ ⟨u,252,f::fs,e⟩ := p4.snoc (loadWord 251 1 6 88 _ _ _ _ _ lean_farms_251 rfl magic)
  let v := set u 5 0x3130304d5241464c
  have p6 : Run 6 _ ⟨v,254,f::fs,e⟩ := p5.snoc (magicLoad u e _)
  have eqWord : v 1 = v 5 := rfl
  have takeBranch : jumpTaken 16 (v 1) (v 5) = true := beq_iff_eq.mpr eqWord
  have p7 : Run 7 _ ⟨v,258,f::fs,e⟩ := p6.snoc (by simp only [step,lean_farms_254,Src.get,ite_true,takeBranch])
  let z := set v 0 0
  have p8 : Run 8 _ ⟨z,259,f::fs,e⟩ := p7.snoc (by simp only [step,lean_farms_258]; rfl)
  let out := set (set (set (set (set z 6 f.r6) 7 f.r7) 8 f.r8) 9 f.r9) 10 f.r10
  have p9 : Run 9 _ ⟨out,f.ret,fs,e⟩ := p8.snoc (checkRet z e f fs)
  exact ⟨_,p9,rfl,rfl,rfl,rfl⟩

end FarmAudit
