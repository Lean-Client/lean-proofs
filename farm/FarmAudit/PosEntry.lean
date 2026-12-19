import FarmAudit.TokenReturn
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

structure PosArgs (s : SvmState) (r : Nat → UInt64) : Prop where
  pos : r 1 = entry s 1
  farm : r 2 = entry s 0
  owner : r 3 = entry s 2
  program : r 4 = dataPtr s + dataLen s

theorem start_to_check_pos (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) :
    ∃ n u f fs e, Run n (start lean_farms s) ⟨u,343,f::fs,e⟩ ∧ fs.map Frame.ret = [126] ∧
      f.ret = 539 ∧ ExitLocals s e f.r6 f.r7 f.r8 f.r9 f.r10 ∧ PosArgs s u ∧ InputAgrees s e := by
  obtain ⟨_,⟨r,k,fs,e⟩,path,pc,zero,stack,agree,loc⟩ := start_after_token machine loads call
  change k = 533 at pc
  subst k
  change r 0 = 0 at zero
  change ExitLocals s e (r 6) (r 7) (r 8) (r 9) (r 10) at loc
  have p1 : Run _ _ ⟨r,534,fs,e⟩ := path.snoc (by simp only [step,lean_farms_533,Src.get,zero]; rfl)
  let a := set r 1 (r 7)
  have p2 : Run _ _ ⟨a,535,fs,e⟩ := p1.snoc (movReg _ _ _ r _ _ lean_farms_534)
  let b := set a 2 (a 6)
  have p3 : Run _ _ ⟨b,536,fs,e⟩ := p2.snoc (movReg _ _ _ a _ _ lean_farms_535)
  let c := set b 3 (entry s 2)
  have sp : b 10 = 0x200002000 := loc.stackPtr
  have addr : b 10 + 0xffffffffffffff90 = 0x200001f90 := by rw [sp]; decide
  have p4 : Run _ _ ⟨c,537,fs,e⟩ := p3.snoc (loadWord _ _ _ _ _ _ b _ _ lean_farms_536 addr loc.ownerSlot)
  let d := set c 4 (c 8)
  have p5 : Run _ _ ⟨d,538,fs,e⟩ := p4.snoc (movReg _ _ _ c _ _ lean_farms_537)
  have depth := congrArg List.length stack
  change (fs.map Frame.ret).length = 1 at depth
  have room : fs.length + 1 < 64 := by simp at depth; omega
  exact ⟨_,_,_,fs,e,p5.snoc (pushCall _ _ d fs e lean_farms_538 room),stack,rfl,loc,
    ⟨loc.posPtr,loc.farmPtr,rfl,loc.programPtr⟩,agree⟩
end FarmAudit
