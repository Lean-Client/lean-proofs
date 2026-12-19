import FarmAudit.ExitLocals
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety
theorem enter_compare_frame (abi : CheckFarmArgs s ⟨r,235,fs,e⟩) (h : InputAgrees s e)
    (returns : fs.map Frame.ret = [518,126]) (call : ExitCall LeanFarms.adapter pid c s p d) :
    ∃ u f, Run 6 ⟨r,235,fs,e⟩ ⟨u,209,f::fs,e⟩ ∧ f.ret = 244 ∧ f.r6 = entry s 0 ∧
      u 1 = entry s 0 + 40 ∧ u 2 = dataPtr s + dataLen s := by
  let a := set r 6 (r 1)
  let b := set a 1 (e.readU8 (r 1 + 2)).toUInt64
  have farm : r 1 = entry s 0 := abi.farm
  have orig : s.readU8 (entry s 0 + 2) ≠ 0 := call.writable.1
  have addr : r 1 + 2 = 0x40000000a := by
    rw [farm]; rfl
  have nz : b 1 ≠ 0 := by
    change (e.readU8 (r 1 + 2)).toUInt64 ≠ 0
    have same : e.readU8 (r 1 + 2) = s.readU8 (r 1 + 2) := h _ (by rw [addr]; decide)
    rw [same,farm]
    exact fun z => orig ((u8_toUInt64_eq _ 0 (by decide)).mp z)
  have takeBranch : jumpTaken 80 (b 1) 0 = true := by
    simp [jumpTaken,nz]
  have p1 : Run 1 ⟨r,235,fs,e⟩ ⟨a,236,fs,e⟩ :=
    (Run.zero _).snoc (movReg 235 6 1 _ _ _ lean_farms_235)
  have p2 : Run 2 _ ⟨b,237,fs,e⟩ := p1.snoc (by simp only [step,lean_farms_236]; rfl)
  have p3 : Run 3 _ ⟨b,241,fs,e⟩ := p2.snoc (by simp only [step,lean_farms_237,Src.get,ite_true,takeBranch])
  let v := set b 1 (b 6)
  have p4 : Run 4 _ ⟨v,242,fs,e⟩ := p3.snoc (movReg 241 1 6 _ _ _ lean_farms_241)
  let q := set v 1 (entry s 0 + 40)
  have p5 : Run 5 _ ⟨q,243,fs,e⟩ := p4.snoc (addImm 242 1 _ _ v fs e lean_farms_242 (congrArg (· + 40) abi.farm))
  have depth := congrArg List.length returns
  have room : ¬64 ≤ fs.length + 1 := by simp at depth; omega
  let frame : Frame := ⟨q 6,q 7,q 8,q 9,q 10,244⟩
  let rr := set q 10 (q 10 + 4096)
  have p6 : Run 6 _ ⟨rr,209,frame::fs,e⟩ := p5.snoc (by simp only [step,lean_farms_243,room,ite_false]; rfl)
  exact ⟨_,frame,p6,rfl,farm,rfl,abi.pid⟩

private theorem magicLoad (r : Nat → UInt64) (e : SvmState) (fs : List Frame) :
    step lean_farms.insns ⟨r,252,fs,e⟩ =
      .running ⟨set r 5 0x3130304d5241464c,254,fs,e⟩ := by
  simp only [step,lean_farms_252]

private theorem checkRet (r : Nat → UInt64) (e : SvmState) (f : Frame) (fs : List Frame) :
    step lean_farms.insns ⟨r,259,f::fs,e⟩ =
      .running ⟨set (set (set (set (set r 6 f.r6) 7 f.r7) 8 f.r8) 9 f.r9) 10 f.r10,f.ret,fs,e⟩ := by
  simp only [step,lean_farms_259]

theorem finish_check_frame (r : Nat → UInt64) (e : SvmState) (f : Frame) (fs : List Frame)
    (one : r 0 = 1) (len : e.readU64 (r 6 + 80) = 152)
    (magic : e.readU64 (r 6 + 88) = 0x3130304d5241464c) :
    ∃ m, Run 9 ⟨r,244,f::fs,e⟩ m ∧ m.pc = f.ret ∧ m.frames = fs ∧ m.env = e ∧ m.reg 0 = 0 ∧ m.reg 6 = f.r6 ∧ m.reg 7 = f.r7 ∧ m.reg 8 = f.r8 ∧ m.reg 9 = f.r9 ∧ m.reg 10 = f.r10 := by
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
  exact ⟨_,p9,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end FarmAudit
