import FarmAudit.ExitPrologue

namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

/-- Entry to the four-word key comparison, after the actual writable-byte branch. -/
theorem enter_owner_compare (abi : CheckFarmArgs s ⟨r,235,fs,e⟩) (h : InputAgrees s e)
    (returns : fs.map Frame.ret = [518,126]) (call : ExitCall LeanFarms.adapter pid c s p d) :
    ∃ m, Run 6 ⟨r,235,fs,e⟩ m ∧ m.pc = 209 ∧ m.frames.map Frame.ret = [244,518,126] ∧
      m.reg 1 = entry s LeanFarms.adapter.xFarm + 40 ∧ m.reg 2 = dataPtr s + dataLen s ∧ m.frames.head?.map Frame.r6 = some (entry s 0) ∧ m.env = e := by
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
  exact ⟨_,p6,rfl,congrArg (244 :: ·) returns,rfl,abi.pid,congrArg some farm,rfl⟩

theorem start_to_owner_compare (machine : Machine s pid) (call : ExitCall LeanFarms.adapter pid c s p d) :
    ∃ n m, Run n (start lean_farms s) m ∧ m.pc = 209 ∧
      m.frames.map Frame.ret = [244,518,126] ∧ m.reg 1 = entry s LeanFarms.adapter.xFarm + 40 ∧
      m.reg 2 = dataPtr s + dataLen s ∧ m.frames.head?.map Frame.r6 = some (entry s 0) ∧ InputAgrees s m.env ∧
      ∀ fuel, run lean_farms (n+fuel) (start lean_farms s) = run lean_farms fuel m := by
  obtain ⟨_,⟨r,pc,fs,e⟩,path,atCheck,frames,abi,h⟩ := start_to_check_farm machine call
  change pc = 235 at atCheck
  subst pc
  obtain ⟨m,tail,pc,returns,left,right,savedFarm,env⟩ := enter_owner_compare abi h frames call
  have full := run_append path tail
  exact ⟨_,m,full,pc,returns,left,right,savedFarm,env ▸ h,run_prefix full⟩

end FarmAudit
