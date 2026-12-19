import FarmAudit.ClaimSourceInfo
namespace FarmAudit.Guard.Pay.Invoke
open LeanSVM Spec Spec.Built FarmSafety

def writesMintInfo (x : Tx) : List StackWrite :=
  (StackWrite.byte 0x200002f7a ((x.base.readU8 (x.account 5 + 3)).toUInt64).toUInt8) ::
  (StackWrite.byte 0x200002f79 ((x.base.readU8 (x.account 5 + 2)).toUInt64).toUInt8) ::
  (StackWrite.byte 0x200002f78 ((x.base.readU8 (x.account 5 + 1)).toUInt64).toUInt8) ::
  (StackWrite.word 0x200002f70 (0x0)) ::
  (StackWrite.word 0x200002f68 (x.account 5 + 40)) ::
  (StackWrite.word 0x200002f60 (x.account 5 + 88)) ::
  (StackWrite.word 0x200002f58 ((x.base.readU64 (x.account 5 + 80)))) ::
  (StackWrite.word 0x200002f50 (x.account 5 + 72)) ::
  (StackWrite.word 0x200002f48 (x.account 5 + 8)) ::
  (writesSourceInfo x)

structure RegsMintInfo (x : Tx) (r : Nat → UInt64) : Prop where
  r0 : r 0 = 0x0
  r6 : r 6 = x.account 6
  r7 : r 7 = x.route.signers
  r8 : r 8 = x.account 5
  r9 : r 9 = x.account 3
  r10 : r 10 = 0x200003000

theorem traceMintInfo (x : Tx) (saved : Region x) (r : Nat → UInt64) (fs : List Frame)
    (regs : RegsSourceInfo x r) (stack : fs.map Frame.ret = [x.route.ret, 147]) :
    ∃ u gs, Run 26 ⟨r,465,fs,image x.base (writesSourceInfo x)⟩ ⟨u,469,gs,image x.base (writesMintInfo x)⟩ ∧
      gs.map Frame.ret = [x.route.ret, 147] ∧ RegsMintInfo x u := by
  have beginRun := Run.zero (Mach.mk r 465 fs (image x.base (writesSourceInfo x)))
  let u465 := set r 1 (0x200003000)
  have path465 : Run _ _ ⟨u465,466,fs,image x.base (writesSourceInfo x)⟩ := beginRun.snoc (step_mov r fs (image x.base (writesSourceInfo x)) _ _ _ _ lean_farms_465 regs.r10)
  let u466 := set u465 1 (0x200002f48)
  have path466 : Run _ _ ⟨u466,467,fs,image x.base (writesSourceInfo x)⟩ := path465.snoc (addImm 466 1 0xffffffffffffff48 (0x200002f48) u465 fs (image x.base (writesSourceInfo x)) lean_farms_466 (address_add (0x200003000) 0xffffffffffffff48 (0x200002f48) (show u465 1 = (0x200003000) from rfl) (rfl)))
  let u467 := set u466 2 (x.account 5)
  have path467 : Run _ _ ⟨u467,468,fs,image x.base (writesSourceInfo x)⟩ := path466.snoc (step_mov u466 fs (image x.base (writesSourceInfo x)) _ _ _ _ lean_farms_467 regs.r8)
  have room468 : fs.length + 1 < 64 := by
    have depth := congrArg List.length stack
    simp at depth
    omega
  let f468 := callerFrame u467 469
  let entered468 := set u467 10 (u467 10 + 4096)
  have sp468 : entered468 10 = (0x200004000) := address_add (0x200003000) 4096 (0x200004000) (show u467 10 = (0x200003000) from regs.r10) rfl
  have path468 : Run _ _ ⟨entered468,399,(f468::fs),image x.base (writesSourceInfo x)⟩ := path467.snoc (pushCall 468 399 u467 fs (image x.base (writesSourceInfo x)) lean_farms_468 room468)
  let u399 := set entered468 3 ((x.base.readU64 (x.account 5 + 80)))
  have path399 : Run _ _ ⟨u399,400,(f468::fs),image x.base (writesSourceInfo x)⟩ := path468.snoc (step_load entered468 (f468::fs) (image x.base (writesSourceInfo x)) _ _ _ _ _ (x.account 5 + 80) ((x.base.readU64 (x.account 5 + 80))) lean_farms_399 (address_add (x.account 5) 0x50 (x.account 5 + 80) (show entered468 2 = (x.account 5) from rfl) (rfl)) (record_word (image_agrees x.base (writesSourceInfo x) (by rcases x with ⟨s,e,amount,k⟩; cases k <;> rfl)) (saved.region 5 (by decide)) 80 (by decide)))
  let u400 := set u399 4 ((x.base.readU8 (x.account 5 + 1)).toUInt64)
  have path400 : Run _ _ ⟨u400,401,(f468::fs),image x.base (writesSourceInfo x)⟩ := path399.snoc (step_load u399 (f468::fs) (image x.base (writesSourceInfo x)) _ _ _ _ _ (x.account 5 + 1) ((x.base.readU8 (x.account 5 + 1)).toUInt64) lean_farms_400 (address_add (x.account 5) 0x1 (x.account 5 + 1) (show u399 2 = (x.account 5) from rfl) (rfl)) (congrArg UInt8.toUInt64 (input_flag (image_agrees x.base (writesSourceInfo x) (by rcases x with ⟨s,e,amount,k⟩; cases k <;> rfl)) (saved.region 5 (by decide)) 1 (by decide))))
  let u401 := set u400 5 ((x.base.readU8 (x.account 5 + 2)).toUInt64)
  have path401 : Run _ _ ⟨u401,402,(f468::fs),image x.base (writesSourceInfo x)⟩ := path400.snoc (step_load u400 (f468::fs) (image x.base (writesSourceInfo x)) _ _ _ _ _ (x.account 5 + 2) ((x.base.readU8 (x.account 5 + 2)).toUInt64) lean_farms_401 (address_add (x.account 5) 0x2 (x.account 5 + 2) (show u400 2 = (x.account 5) from rfl) (rfl)) (congrArg UInt8.toUInt64 (input_flag (image_agrees x.base (writesSourceInfo x) (by rcases x with ⟨s,e,amount,k⟩; cases k <;> rfl)) (saved.region 5 (by decide)) 2 (by decide))))
  let u402 := set u401 6 ((x.base.readU8 (x.account 5 + 3)).toUInt64)
  have path402 : Run _ _ ⟨u402,403,(f468::fs),image x.base (writesSourceInfo x)⟩ := path401.snoc (step_load u401 (f468::fs) (image x.base (writesSourceInfo x)) _ _ _ _ _ (x.account 5 + 3) ((x.base.readU8 (x.account 5 + 3)).toUInt64) lean_farms_402 (address_add (x.account 5) 0x3 (x.account 5 + 3) (show u401 2 = (x.account 5) from rfl) (rfl)) (congrArg UInt8.toUInt64 (input_flag (image_agrees x.base (writesSourceInfo x) (by rcases x with ⟨s,e,amount,k⟩; cases k <;> rfl)) (saved.region 5 (by decide)) 3 (by decide))))
  let u403 := set u402 7 (x.account 5)
  have path403 : Run _ _ ⟨u403,404,(f468::fs),image x.base (writesSourceInfo x)⟩ := path402.snoc (step_mov u402 (f468::fs) (image x.base (writesSourceInfo x)) _ _ _ _ lean_farms_403 rfl)
  let u404 := set u403 7 (x.account 5 + 8)
  have path404 : Run _ _ ⟨u404,405,(f468::fs),image x.base (writesSourceInfo x)⟩ := path403.snoc (addImm 404 7 0x8 (x.account 5 + 8) u403 (f468::fs) (image x.base (writesSourceInfo x)) lean_farms_404 (address_add (x.account 5) 0x8 (x.account 5 + 8) (show u403 7 = (x.account 5) from rfl) (rfl)))
  let xs405 := (StackWrite.word 0x200002f48 (x.account 5 + 8)) :: (writesSourceInfo x)
  have path405 : Run _ _ ⟨u404,406,(f468::fs),image x.base xs405⟩ := path404.snoc (step_store u404 (f468::fs) (image x.base (writesSourceInfo x)) _ _ _ _ _ 0x200002f48 (x.account 5 + 8) lean_farms_405 (address_add (0x200002f48) 0x0 (0x200002f48) (show u404 1 = (0x200002f48) from rfl) (UInt64.add_zero _)) rfl)
  let u406 := set u404 7 (x.account 5)
  have path406 : Run _ _ ⟨u406,407,(f468::fs),image x.base xs405⟩ := path405.snoc (step_mov u404 (f468::fs) (image x.base xs405) _ _ _ _ lean_farms_406 rfl)
  let u407 := set u406 7 (x.account 5 + 72)
  have path407 : Run _ _ ⟨u407,408,(f468::fs),image x.base xs405⟩ := path406.snoc (addImm 407 7 0x48 (x.account 5 + 72) u406 (f468::fs) (image x.base xs405) lean_farms_407 (address_add (x.account 5) 0x48 (x.account 5 + 72) (show u406 7 = (x.account 5) from rfl) (rfl)))
  let xs408 := (StackWrite.word 0x200002f50 (x.account 5 + 72)) :: xs405
  have path408 : Run _ _ ⟨u407,409,(f468::fs),image x.base xs408⟩ := path407.snoc (step_store u407 (f468::fs) (image x.base xs405) _ _ _ _ _ 0x200002f50 (x.account 5 + 72) lean_farms_408 (address_add (0x200002f48) 0x8 (0x200002f50) (show u407 1 = (0x200002f48) from rfl) (rfl)) rfl)
  let xs409 := (StackWrite.word 0x200002f58 ((x.base.readU64 (x.account 5 + 80)))) :: xs408
  have path409 : Run _ _ ⟨u407,410,(f468::fs),image x.base xs409⟩ := path408.snoc (step_store u407 (f468::fs) (image x.base xs408) _ _ _ _ _ 0x200002f58 ((x.base.readU64 (x.account 5 + 80))) lean_farms_409 (address_add (0x200002f48) 0x10 (0x200002f58) (show u407 1 = (0x200002f48) from rfl) (rfl)) rfl)
  let u410 := set u407 3 (x.account 5)
  have path410 : Run _ _ ⟨u410,411,(f468::fs),image x.base xs409⟩ := path409.snoc (step_mov u407 (f468::fs) (image x.base xs409) _ _ _ _ lean_farms_410 rfl)
  let u411 := set u410 3 (x.account 5 + 88)
  have path411 : Run _ _ ⟨u411,412,(f468::fs),image x.base xs409⟩ := path410.snoc (addImm 411 3 0x58 (x.account 5 + 88) u410 (f468::fs) (image x.base xs409) lean_farms_411 (address_add (x.account 5) 0x58 (x.account 5 + 88) (show u410 3 = (x.account 5) from rfl) (rfl)))
  let xs412 := (StackWrite.word 0x200002f60 (x.account 5 + 88)) :: xs409
  have path412 : Run _ _ ⟨u411,413,(f468::fs),image x.base xs412⟩ := path411.snoc (step_store u411 (f468::fs) (image x.base xs409) _ _ _ _ _ 0x200002f60 (x.account 5 + 88) lean_farms_412 (address_add (0x200002f48) 0x18 (0x200002f60) (show u411 1 = (0x200002f48) from rfl) (rfl)) rfl)
  let u413 := set u411 2 (x.account 5 + 40)
  have path413 : Run _ _ ⟨u413,414,(f468::fs),image x.base xs412⟩ := path412.snoc (addImm 413 2 0x28 (x.account 5 + 40) u411 (f468::fs) (image x.base xs412) lean_farms_413 (address_add (x.account 5) 0x28 (x.account 5 + 40) (show u411 2 = (x.account 5) from rfl) (rfl)))
  let xs414 := (StackWrite.word 0x200002f68 (x.account 5 + 40)) :: xs412
  have path414 : Run _ _ ⟨u413,415,(f468::fs),image x.base xs414⟩ := path413.snoc (step_store u413 (f468::fs) (image x.base xs412) _ _ _ _ _ 0x200002f68 (x.account 5 + 40) lean_farms_414 (address_add (0x200002f48) 0x20 (0x200002f68) (show u413 1 = (0x200002f48) from rfl) (rfl)) rfl)
  let xs415 := (StackWrite.word 0x200002f70 (0x0)) :: xs414
  have path415 : Run _ _ ⟨u413,416,(f468::fs),image x.base xs415⟩ := path414.snoc (step_store u413 (f468::fs) (image x.base xs414) _ _ _ _ _ 0x200002f70 (0x0) lean_farms_415 (address_add (0x200002f48) 0x28 (0x200002f70) (show u413 1 = (0x200002f48) from rfl) (rfl)) rfl)
  let xs416 := (StackWrite.byte 0x200002f78 ((x.base.readU8 (x.account 5 + 1)).toUInt64).toUInt8) :: xs415
  have path416 : Run _ _ ⟨u413,417,(f468::fs),image x.base xs416⟩ := path415.snoc (step_store u413 (f468::fs) (image x.base xs415) _ _ _ _ _ 0x200002f78 ((x.base.readU8 (x.account 5 + 1)).toUInt64) lean_farms_416 (address_add (0x200002f48) 0x30 (0x200002f78) (show u413 1 = (0x200002f48) from rfl) (rfl)) rfl)
  let xs417 := (StackWrite.byte 0x200002f79 ((x.base.readU8 (x.account 5 + 2)).toUInt64).toUInt8) :: xs416
  have path417 : Run _ _ ⟨u413,418,(f468::fs),image x.base xs417⟩ := path416.snoc (step_store u413 (f468::fs) (image x.base xs416) _ _ _ _ _ 0x200002f79 ((x.base.readU8 (x.account 5 + 2)).toUInt64) lean_farms_417 (address_add (0x200002f48) 0x31 (0x200002f79) (show u413 1 = (0x200002f48) from rfl) (rfl)) rfl)
  let xs418 := (StackWrite.byte 0x200002f7a ((x.base.readU8 (x.account 5 + 3)).toUInt64).toUInt8) :: xs417
  have path418 : Run _ _ ⟨u413,419,(f468::fs),image x.base xs418⟩ := path417.snoc (step_store u413 (f468::fs) (image x.base xs417) _ _ _ _ _ 0x200002f7a ((x.base.readU8 (x.account 5 + 3)).toUInt64) lean_farms_418 (address_add (0x200002f48) 0x32 (0x200002f7a) (show u413 1 = (0x200002f48) from rfl) (rfl)) rfl)
  let u419 := set u413 0 (0x0)
  have path419 : Run _ _ ⟨u419,420,(f468::fs),image x.base xs418⟩ := path418.snoc (step_mov u413 (f468::fs) (image x.base xs418) _ _ _ _ lean_farms_419 rfl)
  obtain ⟨popped420,exit420,return420,keep420⟩ := pop_result 420 lean_farms_420 u419 f468 fs (image x.base xs418)
  have path420 : Run _ _ ⟨popped420,469,fs,image x.base xs418⟩ := path419.snoc (exit420)
  exact ⟨popped420,fs,path420,stack,⟨return420.trans (show u419 0 = (0x0) from rfl),(keep420.six.trans (show f468.r6 = (x.account 6) from regs.r6)),(keep420.seven.trans (show f468.r7 = (x.route.signers) from regs.r7)),(keep420.eight.trans (show f468.r8 = (x.account 5) from regs.r8)),(keep420.nine.trans (show f468.r9 = (x.account 3) from regs.r9)),(keep420.sp.trans (show f468.r10 = (0x200003000) from regs.r10))⟩⟩
end FarmAudit.Guard.Pay.Invoke
