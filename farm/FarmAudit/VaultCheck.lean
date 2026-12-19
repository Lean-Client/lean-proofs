import FarmAudit.VaultInputs
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

abbrev callerFrame (r : Nat → UInt64) (back : Nat) : Frame := ⟨r 6,r 7,r 8,r 9,r 10,back⟩

theorem pushCall (pc target : Nat) (r : Nat → UInt64) (fs : List Frame) (e : SvmState)
    (ins : lean_farms.insns.getD pc .bad = .call target) (room : fs.length + 1 < 64) :
    step lean_farms.insns ⟨r,pc,fs,e⟩ =
      .running ⟨set r 10 (r 10 + 4096),target,callerFrame r (pc+1)::fs,e⟩ := by
  simp only [step,ins,ite_eq_right (Nat.not_le_of_gt room)]

theorem vault_test (ready : ExitReady s ⟨r,518,fs,e⟩) (zero : r 0 = 0)
    (key : Kit.key e (entry s 4 + 8) = Kit.key e (entry s 0 + 104)) :
    ∃ v, Run 25 ⟨r,518,fs,e⟩ ⟨v,527,fs,e⟩ ∧ ExitReady s ⟨v,527,fs,e⟩ := by
  obtain ⟨returns,agree,loc⟩ := ready
  let a := set r 1 (r 0)
  have p1 : Run 1 ⟨r,518,fs,e⟩ ⟨a,519,fs,e⟩ := (Run.zero _).snoc (movReg 518 1 0 _ _ _ lean_farms_518)
  have a1 : a 1 = 0 := zero
  have p2 : Run 2 _ ⟨a,520,fs,e⟩ := p1.snoc (by simp only [step,lean_farms_519,Src.get,a1]; rfl)
  let b := set a 2 (a 6)
  have p3 : Run 3 _ ⟨b,521,fs,e⟩ := p2.snoc (movReg 520 2 6 _ _ _ lean_farms_520)
  let u := set b 2 (entry s 0 + 104)
  have p4 : Run 4 _ ⟨u,522,fs,e⟩ := p3.snoc (addImm 521 2 _ _ b _ _ lean_farms_521 (congrArg (· + 104) loc.farmPtr))
  have sp : u 10 = 0x200002000 := loc.stackPtr
  have addr : u 10 + 0xffffffffffffff70 = 0x200001f70 := by rw [sp]; decide
  let x := set u 1 (entry s 4)
  have p5 : Run 5 _ ⟨x,523,fs,e⟩ := p4.snoc (loadWord 522 1 10 _ _ _ u fs e lean_farms_522 addr loc.vaultSlot)
  let y := set x 1 (entry s 4 + 8)
  have p6 : Run 6 _ ⟨y,524,fs,e⟩ := p5.snoc (addImm 523 1 _ _ x fs e lean_farms_523 rfl)
  have depth := congrArg List.length returns
  change (fs.map Frame.ret).length = 1 at depth
  have room : fs.length + 1 < 64 := by simp at depth; omega
  let z := set y 10 (y 10 + 4096)
  let f := callerFrame y 525
  have p7 : Run 7 _ ⟨z,209,f::fs,e⟩ := p6.snoc (pushCall _ _ y fs e lean_farms_524 room)
  obtain ⟨⟨q,k,gs,t⟩,cmp,back,frames,env,yes,h6,h7,h8,h9,h10⟩ := compare_equal z e f fs key
  change k = 525 at back
  change gs = fs at frames
  change t = e at env
  subst k gs t
  let v := set q 1 (q 0)
  have p24 : Run 24 _ ⟨v,526,fs,e⟩ := (run_append p7 cmp).snoc (movReg 525 1 0 _ _ _ lean_farms_525)
  have ok : v 1 = 1 := yes
  refine ⟨v,p24.snoc (by simp only [step,lean_farms_526,Src.get,ok]; rfl),returns,agree,?_⟩
  change ExitLocals s e (q 6) (q 7) (q 8) (q 9) (q 10)
  change q 6 = r 6 at h6
  change q 7 = r 7 at h7
  change q 8 = r 8 at h8
  change q 9 = r 9 at h9
  change q 10 = r 10 at h10
  rw [h6,h7,h8,h9,h10]; exact loc

theorem start_after_vault (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) :
    ∃ n m, Run n (start lean_farms s) m ∧ m.pc = 527 ∧ ExitReady s m := by
  obtain ⟨_,⟨r,k,fs,e⟩,path,back,zero,ready⟩ := resume_exit machine loads call
  change k = 518 at back
  subst k
  obtain ⟨v,tail,saved⟩ := vault_test ready zero (vault_keys machine loads call ready.2.1)
  exact ⟨_,_,run_append path tail,rfl,saved⟩

end FarmAudit
