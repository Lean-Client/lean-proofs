import FarmAudit.OpenProbeInput
namespace FarmAudit.Guard.Opening.Probe
open LeanSVM Spec Spec.Built FarmSafety

def writesEnterTransfer (x : Tx) : List StackWrite :=
  (StackWrite.byte 0x200002ff9 (x.decimals.toUInt64).toUInt8) ::
  (StackWrite.word 0x200002ff1 (x.amount)) ::
  (StackWrite.byte 0x200002ff0 (0xc).toUInt8) ::
  (StackWrite.word 0x200002e80 (0x200002ff0)) ::
  (StackWrite.word 0x200002e88 (0x200002f10)) ::
  (StackWrite.word 0x200002e90 (0x200002ed0)) ::
  (StackWrite.word 0x200002e98 (0x200002ea8)) ::
  (StackWrite.word 0x200002ea0 (x.account 6)) ::
  (callerWrites x)

structure RegsEnterTransfer (x : Tx) (r : Nat → UInt64) : Prop where
  r0 : r 0 = 0x200002ff0
  r1 : r 1 = x.account 3
  r2 : r 2 = 0x200001f50
  r3 : r 3 = x.amount
  r4 : r 4 = x.decimals.toUInt64
  r5 : r 5 = 0x200001fa8
  r6 : r 6 = x.account 5
  r7 : r 7 = 0x200001fa8
  r8 : r 8 = x.account 4
  r9 : r 9 = x.account 2
  r10 : r 10 = 0x200003000

theorem traceEnterTransfer (x : Tx) (_saved : Region x) (r : Nat → UInt64) (fs : List Frame)
    (regs : CallRegs x r) (stack : fs.map Frame.ret = [191]) :
    ∃ u gs, Run 22 ⟨r,1942,fs,image x.base (callerWrites x)⟩ ⟨u,442,gs,image x.base (writesEnterTransfer x)⟩ ∧
      gs.map Frame.ret = [1943, 191] ∧ RegsEnterTransfer x u := by
  have beginRun := Run.zero (Mach.mk r 1942 fs (image x.base (callerWrites x)))
  have room1942 : fs.length + 1 < 64 := by
    have depth := congrArg List.length stack
    simp at depth
    omega
  let f1942 := callerFrame r 1943
  let entered1942 := set r 10 (r 10 + 4096)
  have sp1942 : entered1942 10 = (0x200003000) := address_add (0x200002000) 4096 (0x200003000) (show r 10 = (0x200002000) from regs.r10) rfl
  have path1942 : Run _ _ ⟨entered1942,421,(f1942::fs),image x.base (callerWrites x)⟩ := beginRun.snoc (pushCall 1942 421 r fs (image x.base (callerWrites x)) lean_farms_1942 room1942)
  let xs421 := (StackWrite.word 0x200002ea0 (x.account 6)) :: (callerWrites x)
  have path421 : Run _ _ ⟨entered1942,422,(f1942::fs),image x.base xs421⟩ := path1942.snoc (step_store entered1942 (f1942::fs) (image x.base (callerWrites x)) _ _ _ _ _ 0x200002ea0 (x.account 6) lean_farms_421 (address_add (0x200003000) 0xfffffffffffffea0 (0x200002ea0) (show entered1942 10 = (0x200003000) from sp1942) (rfl)) regs.r1)
  let u422 := set entered1942 7 (0x200001fa8)
  have path422 : Run _ _ ⟨u422,423,(f1942::fs),image x.base xs421⟩ := path421.snoc (step_mov entered1942 (f1942::fs) (image x.base xs421) _ _ _ _ lean_farms_422 regs.r5)
  let u423 := set u422 1 (x.account 3)
  have path423 : Run _ _ ⟨u423,424,(f1942::fs),image x.base xs421⟩ := path422.snoc (step_load u422 (f1942::fs) (image x.base xs421) _ _ _ _ _ (0x200001f50) (x.account 3) lean_farms_423 (address_add (0x200001f50) 0x0 (0x200001f50) (show u422 2 = (0x200001f50) from regs.r2) (UInt64.add_zero _)) (image_word x.base 0x200001f50 xs421 (v := (x.account 3)) rfl))
  let u424 := set u423 8 (x.account 4)
  have path424 : Run _ _ ⟨u424,425,(f1942::fs),image x.base xs421⟩ := path423.snoc (step_load u423 (f1942::fs) (image x.base xs421) _ _ _ _ _ (0x200001f58) (x.account 4) lean_farms_424 (address_add (0x200001f50) 0x8 (0x200001f58) (show u423 2 = (0x200001f50) from regs.r2) (rfl)) (image_word x.base 0x200001f58 xs421 (v := (x.account 4)) rfl))
  let u425 := set u424 9 (x.account 2)
  have path425 : Run _ _ ⟨u425,426,(f1942::fs),image x.base xs421⟩ := path424.snoc (step_load u424 (f1942::fs) (image x.base xs421) _ _ _ _ _ (0x200001f60) (x.account 2) lean_farms_425 (address_add (0x200001f50) 0x10 (0x200001f60) (show u424 2 = (0x200001f50) from regs.r2) (rfl)) (image_word x.base 0x200001f60 xs421 (v := (x.account 2)) rfl))
  let u426 := set u425 6 (x.account 5)
  have path426 : Run _ _ ⟨u426,427,(f1942::fs),image x.base xs421⟩ := path425.snoc (step_load u425 (f1942::fs) (image x.base xs421) _ _ _ _ _ (0x200001f68) (x.account 5) lean_farms_426 (address_add (0x200001f50) 0x18 (0x200001f68) (show u425 2 = (0x200001f50) from regs.r2) (rfl)) (image_word x.base 0x200001f68 xs421 (v := (x.account 5)) rfl))
  let u427 := set u426 0 (0x200003000)
  have path427 : Run _ _ ⟨u427,428,(f1942::fs),image x.base xs421⟩ := path426.snoc (step_mov u426 (f1942::fs) (image x.base xs421) _ _ _ _ lean_farms_427 sp1942)
  let u428 := set u427 0 (0x200002ea8)
  have path428 : Run _ _ ⟨u428,429,(f1942::fs),image x.base xs421⟩ := path427.snoc (addImm 428 0 0xfffffffffffffea8 (0x200002ea8) u427 (f1942::fs) (image x.base xs421) lean_farms_428 (address_add (0x200003000) 0xfffffffffffffea8 (0x200002ea8) (show u427 0 = (0x200003000) from rfl) (rfl)))
  let xs429 := (StackWrite.word 0x200002e98 (0x200002ea8)) :: xs421
  have path429 : Run _ _ ⟨u428,430,(f1942::fs),image x.base xs429⟩ := path428.snoc (step_store u428 (f1942::fs) (image x.base xs421) _ _ _ _ _ 0x200002e98 (0x200002ea8) lean_farms_429 (address_add (0x200003000) 0xfffffffffffffe98 (0x200002e98) (show u428 10 = (0x200003000) from sp1942) (rfl)) rfl)
  let u430 := set u428 0 (0x200003000)
  have path430 : Run _ _ ⟨u430,431,(f1942::fs),image x.base xs429⟩ := path429.snoc (step_mov u428 (f1942::fs) (image x.base xs429) _ _ _ _ lean_farms_430 sp1942)
  let u431 := set u430 0 (0x200002ed0)
  have path431 : Run _ _ ⟨u431,432,(f1942::fs),image x.base xs429⟩ := path430.snoc (addImm 431 0 0xfffffffffffffed0 (0x200002ed0) u430 (f1942::fs) (image x.base xs429) lean_farms_431 (address_add (0x200003000) 0xfffffffffffffed0 (0x200002ed0) (show u430 0 = (0x200003000) from rfl) (rfl)))
  let xs432 := (StackWrite.word 0x200002e90 (0x200002ed0)) :: xs429
  have path432 : Run _ _ ⟨u431,433,(f1942::fs),image x.base xs432⟩ := path431.snoc (step_store u431 (f1942::fs) (image x.base xs429) _ _ _ _ _ 0x200002e90 (0x200002ed0) lean_farms_432 (address_add (0x200003000) 0xfffffffffffffe90 (0x200002e90) (show u431 10 = (0x200003000) from sp1942) (rfl)) rfl)
  let u433 := set u431 0 (0x200003000)
  have path433 : Run _ _ ⟨u433,434,(f1942::fs),image x.base xs432⟩ := path432.snoc (step_mov u431 (f1942::fs) (image x.base xs432) _ _ _ _ lean_farms_433 sp1942)
  let u434 := set u433 0 (0x200002f10)
  have path434 : Run _ _ ⟨u434,435,(f1942::fs),image x.base xs432⟩ := path433.snoc (addImm 434 0 0xffffffffffffff10 (0x200002f10) u433 (f1942::fs) (image x.base xs432) lean_farms_434 (address_add (0x200003000) 0xffffffffffffff10 (0x200002f10) (show u433 0 = (0x200003000) from rfl) (rfl)))
  let xs435 := (StackWrite.word 0x200002e88 (0x200002f10)) :: xs432
  have path435 : Run _ _ ⟨u434,436,(f1942::fs),image x.base xs435⟩ := path434.snoc (step_store u434 (f1942::fs) (image x.base xs432) _ _ _ _ _ 0x200002e88 (0x200002f10) lean_farms_435 (address_add (0x200003000) 0xfffffffffffffe88 (0x200002e88) (show u434 10 = (0x200003000) from sp1942) (rfl)) rfl)
  let u436 := set u434 0 (0x200003000)
  have path436 : Run _ _ ⟨u436,437,(f1942::fs),image x.base xs435⟩ := path435.snoc (step_mov u434 (f1942::fs) (image x.base xs435) _ _ _ _ lean_farms_436 sp1942)
  let u437 := set u436 0 (0x200002ff0)
  have path437 : Run _ _ ⟨u437,438,(f1942::fs),image x.base xs435⟩ := path436.snoc (addImm 437 0 0xfffffffffffffff0 (0x200002ff0) u436 (f1942::fs) (image x.base xs435) lean_farms_437 (address_add (0x200003000) 0xfffffffffffffff0 (0x200002ff0) (show u436 0 = (0x200003000) from rfl) (rfl)))
  let xs438 := (StackWrite.word 0x200002e80 (0x200002ff0)) :: xs435
  have path438 : Run _ _ ⟨u437,439,(f1942::fs),image x.base xs438⟩ := path437.snoc (step_store u437 (f1942::fs) (image x.base xs435) _ _ _ _ _ 0x200002e80 (0x200002ff0) lean_farms_438 (address_add (0x200003000) 0xfffffffffffffe80 (0x200002e80) (show u437 10 = (0x200003000) from sp1942) (rfl)) rfl)
  let xs439 := (StackWrite.byte 0x200002ff0 (0xc).toUInt8) :: xs438
  have path439 : Run _ _ ⟨u437,440,(f1942::fs),image x.base xs439⟩ := path438.snoc (step_store u437 (f1942::fs) (image x.base xs438) _ _ _ _ _ 0x200002ff0 (0xc) lean_farms_439 (address_add (0x200003000) 0xfffffffffffffff0 (0x200002ff0) (show u437 10 = (0x200003000) from sp1942) (rfl)) rfl)
  let xs440 := (StackWrite.word 0x200002ff1 (x.amount)) :: xs439
  have path440 : Run _ _ ⟨u437,441,(f1942::fs),image x.base xs440⟩ := path439.snoc (step_store u437 (f1942::fs) (image x.base xs439) _ _ _ _ _ 0x200002ff1 (x.amount) lean_farms_440 (address_add (0x200003000) 0xfffffffffffffff1 (0x200002ff1) (show u437 10 = (0x200003000) from sp1942) (rfl)) regs.r3)
  let xs441 := (StackWrite.byte 0x200002ff9 (x.decimals.toUInt64).toUInt8) :: xs440
  have path441 : Run _ _ ⟨u437,442,(f1942::fs),image x.base xs441⟩ := path440.snoc (step_store u437 (f1942::fs) (image x.base xs440) _ _ _ _ _ 0x200002ff9 (x.decimals.toUInt64) lean_farms_441 (address_add (0x200003000) 0xfffffffffffffff9 (0x200002ff9) (show u437 10 = (0x200003000) from sp1942) (rfl)) regs.r4)
  exact ⟨u437,(f1942::fs),path441,(congrArg (1943 :: ·) stack),⟨rfl,rfl,regs.r2,regs.r3,regs.r4,regs.r5,rfl,rfl,rfl,rfl,sp1942⟩⟩
end FarmAudit.Guard.Opening.Probe
