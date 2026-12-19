import FarmAudit.PosInputs
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

private theorem call_equal (r : Nat → UInt64) (fs : List Frame) (e : SvmState) (pc : Nat)
    (ins : lean_farms.insns.getD pc .bad = .call 209) (room : fs.length + 1 < 64)
    (eq : Kit.key e (r 1) = Kit.key e (r 2)) :
    ∃ v, Run 17 ⟨r,pc,fs,e⟩ ⟨v,pc+1,fs,e⟩ ∧ v 0 = 1 ∧ Restored (callerFrame r (pc+1)) v := by
  let u := set r 10 (r 10+4096)
  let f := callerFrame r (pc+1)
  have begin : Run 1 ⟨r,pc,fs,e⟩ ⟨u,209,f::fs,e⟩ := (Run.zero _).snoc (pushCall _ _ r _ _ ins room)
  obtain ⟨⟨q,k,gs,t⟩,inner,ret,stack,env,one,six,seven,eight,nine,sp⟩ := compare_equal u e f fs eq
  change k = pc+1 at ret
  change gs = fs at stack
  change t = e at env
  subst k gs t
  exact ⟨q,run_append begin inner,one,⟨six,seven,eight,nine,sp⟩⟩

theorem pos_return (r : Nat → UInt64) (f : Frame) (fs : List Frame) (e : SvmState)
    (room : (f::fs).length + 1 < 64) (ok : LeanFarms.PosOk e (r 1) (r 2) (r 3) (r 4)) :
    ∃ n v, Run n ⟨r,343,f::fs,e⟩ ⟨v,f.ret,fs,e⟩ ∧ v 0 = 0 ∧ Restored f v := by
  obtain ⟨⟨writable,program,size⟩,magic,farm,owner,signer⟩ := ok
  have path := Run.zero (Mach.mk r 343 (f::fs) e)
  let a343 := set r 6 (r 1)
  have p343 : Run _ _ ⟨a343,344,f::fs,e⟩ := path.snoc (movReg _ _ _ r _ _ lean_farms_343)
  let a344 := set a343 7 (a343 2)
  have p344 : Run _ _ ⟨a344,345,f::fs,e⟩ := p343.snoc (movReg _ _ _ a343 _ _ lean_farms_344)
  let a345 := set a344 8 (a344 3)
  have p345 : Run _ _ ⟨a345,346,f::fs,e⟩ := p344.snoc (movReg _ _ _ a344 _ _ lean_farms_345)
  let a346 := set a345 1 (e.readU8 (a345 6 + 2)).toUInt64
  have p346 : Run _ _ ⟨a346,347,f::fs,e⟩ := p345.snoc (by simp only [step,lean_farms_346]; rfl)
  have nz346 : a346 1 ≠ 0 := by
    change (e.readU8 (_ + 2)).toUInt64 ≠ 0
    exact fun h => writable ((u8_toUInt64_eq _ 0 (by decide)).mp h)
  have j347 : jumpTaken 80 (a346 1) 0 = true := by simp [jumpTaken,nz346]
  have p347 : Run _ _ ⟨a346,351,f::fs,e⟩ := p346.snoc (by simp only [step,lean_farms_347,Src.get,ite_true,j347])
  let a351 := set a346 1 (a346 6)
  have p351 : Run _ _ ⟨a351,352,f::fs,e⟩ := p347.snoc (movReg _ _ _ a346 _ _ lean_farms_351)
  let a352 := set a351 1 (a351 1 + 40)
  have p352 : Run _ _ ⟨a352,353,f::fs,e⟩ := p351.snoc (addImm _ _ _ _ a351 _ _ lean_farms_352 rfl)
  let a353 := set a352 2 (a352 4)
  have p353 : Run _ _ ⟨a353,354,f::fs,e⟩ := p352.snoc (movReg _ _ _ a352 _ _ lean_farms_353)
  obtain ⟨progReg,progCmp,progOne,progKeep⟩ := call_equal a353 _ e 354 lean_farms_354 room (program)
  have p354 : Run _ _ ⟨progReg,355,f::fs,e⟩ := run_append p353 progCmp
  let a355 := set progReg 1 (progReg 0)
  have p355 : Run _ _ ⟨a355,356,f::fs,e⟩ := p354.snoc (movReg _ _ _ progReg _ _ lean_farms_355)
  have val356 : a355 1 = 1 := progOne
  have p356 : Run _ _ ⟨a355,357,f::fs,e⟩ := p355.snoc (by simp only [step,lean_farms_356,Src.get,val356]; rfl)
  let a357 := set a355 1 104
  have p357 : Run _ _ ⟨a357,358,f::fs,e⟩ := p356.snoc (loadWord _ _ _ _ _ _ a355 _ _ lean_farms_357 (congrArg (· + 80) progKeep.six) size)
  have val358 : a357 1 = 104 := rfl
  have p358 : Run _ _ ⟨a357,362,f::fs,e⟩ := p357.snoc (by simp only [step,lean_farms_358,Src.get,val358]; rfl)
  let a362 := set a357 1 0x313030534f50464c
  have p362 : Run _ _ ⟨a362,363,f::fs,e⟩ := p358.snoc (loadWord _ _ _ _ _ _ a357 _ _ lean_farms_362 (congrArg (· + 88) progKeep.six) magic)
  let a363 := set a362 5 0x313030534f50464c
  have p363 : Run _ _ ⟨a363,365,f::fs,e⟩ := p362.snoc (lddw_reg _ _ _ _ _ _ lean_farms_363)
  have test365 : jumpTaken 80 (a363 1) (a363 5) = false := by change jumpTaken 80 0x313030534f50464c 0x313030534f50464c = false; decide
  have p365 : Run _ _ ⟨a363,366,f::fs,e⟩ := p363.snoc (by simp only [step,lean_farms_365,Src.get,ite_true,test365,Bool.false_eq_true,ite_false])
  let a366 := set a363 2 (a363 6)
  have p366 : Run _ _ ⟨a366,367,f::fs,e⟩ := p365.snoc (movReg _ _ _ a363 _ _ lean_farms_366)
  let a367 := set a366 2 (a366 2 + 96)
  have p367 : Run _ _ ⟨a367,368,f::fs,e⟩ := p366.snoc (addImm _ _ _ _ a366 _ _ lean_farms_367 rfl)
  let a368 := set a367 1 (a367 7)
  have p368 : Run _ _ ⟨a368,369,f::fs,e⟩ := p367.snoc (movReg _ _ _ a367 _ _ lean_farms_368)
  let a369 := set a368 1 (a368 1 + 8)
  have p369 : Run _ _ ⟨a369,370,f::fs,e⟩ := p368.snoc (addImm _ _ _ _ a368 _ _ lean_farms_369 rfl)
  obtain ⟨farmReg,farmCmp,farmOne,farmKeep⟩ := call_equal a369 _ e 370 lean_farms_370 room (by change Kit.key e (progReg 7 + 8) = Kit.key e (progReg 6 + 96); rw [progKeep.seven,progKeep.six]; exact farm)
  have p370 : Run _ _ ⟨farmReg,371,f::fs,e⟩ := run_append p369 farmCmp
  let a371 := set farmReg 1 (farmReg 0)
  have p371 : Run _ _ ⟨a371,372,f::fs,e⟩ := p370.snoc (movReg _ _ _ farmReg _ _ lean_farms_371)
  have val372 : a371 1 = 1 := farmOne
  have p372 : Run _ _ ⟨a371,375,f::fs,e⟩ := p371.snoc (by simp only [step,lean_farms_372,Src.get,val372]; rfl)
  let a375 := set a371 2 (a371 6)
  have p375 : Run _ _ ⟨a375,376,f::fs,e⟩ := p372.snoc (movReg _ _ _ a371 _ _ lean_farms_375)
  let a376 := set a375 2 (a375 2 + 128)
  have p376 : Run _ _ ⟨a376,377,f::fs,e⟩ := p375.snoc (addImm _ _ _ _ a375 _ _ lean_farms_376 rfl)
  let a377 := set a376 1 (a376 8)
  have p377 : Run _ _ ⟨a377,378,f::fs,e⟩ := p376.snoc (movReg _ _ _ a376 _ _ lean_farms_377)
  let a378 := set a377 1 (a377 1 + 8)
  have p378 : Run _ _ ⟨a378,379,f::fs,e⟩ := p377.snoc (addImm _ _ _ _ a377 _ _ lean_farms_378 rfl)
  obtain ⟨ownReg,ownCmp,ownOne,ownKeep⟩ := call_equal a378 _ e 379 lean_farms_379 room (by change Kit.key e (farmReg 8 + 8) = Kit.key e (farmReg 6 + 128); rw [farmKeep.eight.trans progKeep.eight,farmKeep.six.trans progKeep.six]; exact owner)
  have p379 : Run _ _ ⟨ownReg,380,f::fs,e⟩ := run_append p378 ownCmp
  let a380 := set ownReg 1 (ownReg 0)
  have p380 : Run _ _ ⟨a380,381,f::fs,e⟩ := p379.snoc (movReg _ _ _ ownReg _ _ lean_farms_380)
  have val381 : a380 1 = 1 := ownOne
  have p381 : Run _ _ ⟨a380,382,f::fs,e⟩ := p380.snoc (by simp only [step,lean_farms_381,Src.get,val381]; rfl)
  let a382 := set a380 1 (e.readU8 (a380 8 + 1)).toUInt64
  have p382 : Run _ _ ⟨a382,383,f::fs,e⟩ := p381.snoc (by simp only [step,lean_farms_382]; rfl)
  have nz382 : a382 1 ≠ 0 := by
    change (e.readU8 (_ + 1)).toUInt64 ≠ 0
    rw [show a380 8 = r 3 from ownKeep.eight.trans (farmKeep.eight.trans progKeep.eight)]
    exact fun h => signer ((u8_toUInt64_eq _ 0 (by decide)).mp h)
  have j383 : jumpTaken 16 (a382 1) 0 = false := by simp [jumpTaken,nz382]
  have p383 : Run _ _ ⟨a382,384,f::fs,e⟩ := p382.snoc (by simp only [step,lean_farms_383,Src.get,ite_true,j383,Bool.false_eq_true,ite_false])
  let a384 := set a382 0 0
  have p384 : Run _ _ ⟨a384,385,f::fs,e⟩ := p383.snoc (by simp only [step,lean_farms_384]; rfl)
  obtain ⟨v,ret,out,keep⟩ := pop_result 385 lean_farms_385 a384 f fs e
  exact ⟨_,v,p384.snoc ret,out,keep⟩
end FarmAudit
