import FarmAudit.MintScan
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

private theorem known_kind (r : Nat → UInt64) (f : Frame) (fs : List Frame) (e : SvmState)
    (key : Kit.key e (r 1) = Kit.tokenProgramKey ∨ Kit.key e (r 1) = FarmSafety.token2022Key) :
    ∃ n v, Run n ⟨r,265,f::fs,e⟩ ⟨v,f.ret,fs,e⟩ ∧ v 0 ≠ 0 ∧ Restored f v := by
  rcases key with a | b
  · obtain ⟨n,v,h,z,keep⟩ := kind_spl r f fs e a
    exact ⟨n,v,h,by rw [z]; decide,keep⟩
  · obtain ⟨n,v,h,z,keep⟩ := kind_extended r f fs e b
    exact ⟨n,v,h,by rw [z]; decide,keep⟩

theorem token_return (r : Nat → UInt64) (f : Frame) (fs : List Frame) (e : SvmState)
    (room : (f::fs).length + 1 < 64)
    (key : Kit.key e (r 1 + 8) = Kit.tokenProgramKey ∨ Kit.key e (r 1 + 8) = FarmSafety.token2022Key)
    (allowed : Mint2022Ok (fun j => e.mem (r 2 + 88 + j)) (e.readU64 (r 2 + 80))) :
    ∃ n v, Run n ⟨r,328,f::fs,e⟩ ⟨v,f.ret,fs,e⟩ ∧ v 0 = 0 ∧ Restored f v := by
  let a := set r 6 (r 2)
  let b := set a 1 (r 1+8)
  have p1 : Run 1 ⟨r,328,f::fs,e⟩ ⟨a,329,f::fs,e⟩ :=
    (Run.zero _).snoc (movReg 328 6 2 r _ _ lean_farms_328)
  have p2 : Run 2 _ ⟨b,330,f::fs,e⟩ := p1.snoc (addImm 329 1 8 _ a _ _ lean_farms_329 rfl)
  let c := set b 10 (b 10+4096)
  let g := callerFrame b 331
  have p3 : Run 3 _ ⟨c,265,g::f::fs,e⟩ := p2.snoc (pushCall _ _ b _ e lean_farms_330 room)
  obtain ⟨_,v,classify,nonzero,keep⟩ := known_kind c g (f::fs) e key
  let w := set v 1 (v 0)
  have pc331 : Run _ _ ⟨w,332,f::fs,e⟩ := (run_append p3 classify).snoc (movReg 331 1 0 v _ _ lean_farms_331)
  have skip : jumpTaken 16 (w 1) 0 = false := beq_eq_false_iff_ne.mpr nonzero
  have pc332 : Run _ _ ⟨w,333,f::fs,e⟩ := pc331.snoc (by simp only [step,lean_farms_332,Src.get,ite_true,skip,Bool.false_eq_true,ite_false])
  have mint : w 6 = r 2 := keep.six
  let x := set w 2 (e.readU64 (r 2+80))
  have pc333 : Run _ _ ⟨x,334,f::fs,e⟩ := pc332.snoc (loadWord 333 2 6 80 _ _ w _ e lean_farms_333 (congrArg (· + 80) mint) rfl)
  let y := set x 1 (x 6)
  have pc334 : Run _ _ ⟨y,335,f::fs,e⟩ := pc333.snoc (movReg _ _ _ x _ _ lean_farms_334)
  let z := set y 1 (r 2+88)
  have pc335 : Run _ _ ⟨z,336,f::fs,e⟩ := pc334.snoc (addImm _ _ _ _ y _ _ lean_farms_335 (congrArg (· + 88) mint))
  let j := set z 3 166
  have pc336 : Run _ _ ⟨j,337,f::fs,e⟩ := pc335.snoc (by simp only [step,lean_farms_336]; rfl)
  let k := set j 4 8
  have pc337 : Run _ _ ⟨k,338,f::fs,e⟩ := pc336.snoc (by simp only [step,lean_farms_337]; rfl)
  let u := set k 10 (k 10+4096)
  let h := callerFrame k 339
  have pc338 : Run _ _ ⟨u,307,h::f::fs,e⟩ := pc337.snoc (pushCall _ _ k _ e lean_farms_338 room)
  obtain ⟨_,o,scan,ok,_⟩ := scan_allowed 8 u e h (f::fs) rfl allowed
  obtain ⟨last,ret,out,pres⟩ := pop_result 339 lean_farms_339 o f fs e
  exact ⟨_,last,(run_append pc338 scan).snoc ret,out.trans ok,pres⟩

theorem start_after_token (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) :
    ∃ n m, Run n (start lean_farms s) m ∧ m.pc = 533 ∧ m.reg 0 = 0 ∧ ExitReady s m := by
  obtain ⟨_,r,f,fs,e,path,stack,back,localArgs,tok,mint,agree⟩ := start_token_call machine loads call
  have depth := congrArg List.length stack
  change (fs.map Frame.ret).length = 1 at depth
  have room : (f::fs).length + 1 < 64 := by simp at depth; simp; omega
  obtain ⟨_,v,tail,zero,pres⟩ := token_return r f fs e room
    (by rw [tok]; exact token_words machine call agree)
    (by rw [mint]; exact mint_extensions machine loads call agree)
  refine ⟨_,_,run_append path tail,back,zero,stack,agree,?_⟩
  change ExitLocals s e (v 6) (v 7) (v 8) (v 9) (v 10)
  rw [pres.six,pres.seven,pres.eight,pres.nine,pres.sp]; exact localArgs
end FarmAudit
