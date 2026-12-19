import FarmAudit.VaultCheck
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

theorem length_to_token (ready : ExitReady s ⟨r,527,fs,e⟩)
    (len : 165 ≤ e.readU64 (entry s 3 + 80)) :
    ∃ u f, Run 6 ⟨r,527,fs,e⟩ ⟨u,328,f::fs,e⟩ ∧ f.ret = 533 ∧
      ExitLocals s e f.r6 f.r7 f.r8 f.r9 f.r10 ∧
      u 1 = entry s 7 ∧ u 2 = entry s 5 := by
  obtain ⟨returns,_,loc⟩ := ready
  have sp : r 10 = 0x200002000 := loc.stackPtr
  let a := set r 1 (entry s 3)
  have a0 : r 10 + 0xffffffffffffff88 = 0x200001f88 := by rw [sp]; decide
  have p1 : Run 1 ⟨r,527,fs,e⟩ ⟨a,528,fs,e⟩ :=
    (Run.zero _).snoc (loadWord 527 1 10 _ _ _ _ _ _ lean_farms_527 a0 loc.destSlot)
  let n := e.readU64 (entry s 3 + 80)
  let b := set a 1 n
  have p2 : Run 2 _ ⟨b,529,fs,e⟩ := p1.snoc (loadWord 528 1 1 80 _ n a fs e lean_farms_528 rfl rfl)
  have skip : jumpTaken 160 (b 1) 165 = false := decide_eq_false (UInt64.not_lt.mpr len)
  have p3 : Run 3 _ ⟨b,530,fs,e⟩ := p2.snoc (by simp only [step,lean_farms_529,Src.get,ite_true,skip,Bool.false_eq_true,ite_false])
  let v := set b 1 (entry s 7)
  have spb : b 10 = 0x200002000 := sp
  have a1 : b 10 + 0xffffffffffffff78 = 0x200001f78 := by rw [spb]; decide
  have p4 : Run 4 _ ⟨v,531,fs,e⟩ := p3.snoc (loadWord 530 1 10 _ _ _ b fs e lean_farms_530 a1 loc.tokenSlot)
  let q := set v 2 (v 9)
  have p5 : Run 5 _ ⟨q,532,fs,e⟩ := p4.snoc (movReg 531 2 9 v fs e lean_farms_531)
  have depth := congrArg List.length returns
  change (fs.map Frame.ret).length = 1 at depth
  have room : fs.length + 1 < 64 := by simp at depth; omega
  exact ⟨_,_,p5.snoc (pushCall 532 328 q fs e lean_farms_532 room),rfl,loc,rfl,loc.mintPtr⟩

/-- The outer frame and all five spill slots remain available on return from checkToken. -/
theorem start_token_call (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) :
    ∃ n u f fs e, Run n (start lean_farms s) ⟨u,328,f::fs,e⟩ ∧ fs.map Frame.ret = [126] ∧
      f.ret = 533 ∧ ExitLocals s e f.r6 f.r7 f.r8 f.r9 f.r10 ∧
      u 1 = entry s 7 ∧ u 2 = entry s 5 ∧ InputAgrees s e := by
  obtain ⟨_,⟨r,k,fs,e⟩,path,pc,ready⟩ := start_after_vault machine loads call
  change k = 527 at pc
  subst k
  obtain ⟨u,f,more,ret,loc,tok,mint⟩ := length_to_token ready (destination_length machine loads call ready.2.1)
  exact ⟨_,u,f,fs,e,run_append path more,ready.1,ret,loc,tok,mint,ready.2.1⟩

end FarmAudit
