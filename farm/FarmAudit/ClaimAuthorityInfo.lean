import FarmAudit.ClaimDestInfo
namespace FarmAudit.Guard.Pay.Invoke
open LeanSVM Spec Spec.Built FarmSafety

def writesAuthorityInfo (x : Tx) : List StackWrite :=
  (StackWrite.byte 0x200002fea ((x.base.readU8 (x.account 6 + 3)).toUInt64).toUInt8) ::
  (StackWrite.byte 0x200002fe9 ((x.base.readU8 (x.account 6 + 2)).toUInt64).toUInt8) ::
  (StackWrite.byte 0x200002fe8 ((x.base.readU8 (x.account 6 + 1)).toUInt64).toUInt8) ::
  (StackWrite.word 0x200002fe0 (0x0)) ::
  (StackWrite.word 0x200002fd8 (x.account 6 + 40)) ::
  (StackWrite.word 0x200002fd0 (x.account 6 + 88)) ::
  (StackWrite.word 0x200002fc8 ((x.base.readU64 (x.account 6 + 80)))) ::
  (StackWrite.word 0x200002fc0 (x.account 6 + 72)) ::
  (StackWrite.word 0x200002fb8 (x.account 6 + 8)) ::
  (writesDestInfo x)

structure RegsAuthorityInfo (x : Tx) (r : Nat → UInt64) : Prop where
  r0 : r 0 = 0x0
  r6 : r 6 = x.account 6
  r7 : r 7 = x.route.signers
  r8 : r 8 = x.account 5
  r9 : r 9 = x.account 3
  r10 : r 10 = 0x200003000

theorem traceAuthorityInfo (x : Tx) (saved : Region x) (r : Nat → UInt64) (fs : List Frame)
    (regs : RegsDestInfo x r) (stack : fs.map Frame.ret = [x.route.ret, 147]) :
    ∃ u gs, Run 26 ⟨r,473,fs,image x.base (writesDestInfo x)⟩ ⟨u,477,gs,image x.base (writesAuthorityInfo x)⟩ ∧
      gs.map Frame.ret = [x.route.ret, 147] ∧ RegsAuthorityInfo x u := by
  have beginRun := Run.zero (Mach.mk r 473 fs (image x.base (writesDestInfo x)))
  let u473 := set r 1 (0x200003000)
  have path473 : Run _ _ ⟨u473,474,fs,image x.base (writesDestInfo x)⟩ := beginRun.snoc (step_mov r fs (image x.base (writesDestInfo x)) _ _ _ _ lean_farms_473 regs.r10)
  let u474 := set u473 1 (0x200002fb8)
  have path474 : Run _ _ ⟨u474,475,fs,image x.base (writesDestInfo x)⟩ := path473.snoc (addImm 474 1 0xffffffffffffffb8 (0x200002fb8) u473 fs (image x.base (writesDestInfo x)) lean_farms_474 (address_add (0x200003000) 0xffffffffffffffb8 (0x200002fb8) (show u473 1 = (0x200003000) from rfl) (rfl)))
  let u475 := set u474 2 (x.account 6)
  have path475 : Run _ _ ⟨u475,476,fs,image x.base (writesDestInfo x)⟩ := path474.snoc (step_mov u474 fs (image x.base (writesDestInfo x)) _ _ _ _ lean_farms_475 regs.r6)
  have room476 : fs.length + 1 < 64 := by
    have depth := congrArg List.length stack
    simp at depth
    omega
  let f476 := callerFrame u475 477
  let entered476 := set u475 10 (u475 10 + 4096)
  have sp476 : entered476 10 = (0x200004000) := address_add (0x200003000) 4096 (0x200004000) (show u475 10 = (0x200003000) from regs.r10) rfl
  have path476 : Run _ _ ⟨entered476,399,(f476::fs),image x.base (writesDestInfo x)⟩ := path475.snoc (pushCall 476 399 u475 fs (image x.base (writesDestInfo x)) lean_farms_476 room476)
  let u399 := set entered476 3 ((x.base.readU64 (x.account 6 + 80)))
  have path399 : Run _ _ ⟨u399,400,(f476::fs),image x.base (writesDestInfo x)⟩ := path476.snoc (step_load entered476 (f476::fs) (image x.base (writesDestInfo x)) _ _ _ _ _ (x.account 6 + 80) ((x.base.readU64 (x.account 6 + 80))) lean_farms_399 (address_add (x.account 6) 0x50 (x.account 6 + 80) (show entered476 2 = (x.account 6) from rfl) (rfl)) (record_word (image_agrees x.base (writesDestInfo x) (by rcases x with ⟨s,e,amount,k⟩; cases k <;> rfl)) (saved.region 6 (by decide)) 80 (by decide)))
  let u400 := set u399 4 ((x.base.readU8 (x.account 6 + 1)).toUInt64)
  have path400 : Run _ _ ⟨u400,401,(f476::fs),image x.base (writesDestInfo x)⟩ := path399.snoc (step_load u399 (f476::fs) (image x.base (writesDestInfo x)) _ _ _ _ _ (x.account 6 + 1) ((x.base.readU8 (x.account 6 + 1)).toUInt64) lean_farms_400 (address_add (x.account 6) 0x1 (x.account 6 + 1) (show u399 2 = (x.account 6) from rfl) (rfl)) (congrArg UInt8.toUInt64 (input_flag (image_agrees x.base (writesDestInfo x) (by rcases x with ⟨s,e,amount,k⟩; cases k <;> rfl)) (saved.region 6 (by decide)) 1 (by decide))))
  let u401 := set u400 5 ((x.base.readU8 (x.account 6 + 2)).toUInt64)
  have path401 : Run _ _ ⟨u401,402,(f476::fs),image x.base (writesDestInfo x)⟩ := path400.snoc (step_load u400 (f476::fs) (image x.base (writesDestInfo x)) _ _ _ _ _ (x.account 6 + 2) ((x.base.readU8 (x.account 6 + 2)).toUInt64) lean_farms_401 (address_add (x.account 6) 0x2 (x.account 6 + 2) (show u400 2 = (x.account 6) from rfl) (rfl)) (congrArg UInt8.toUInt64 (input_flag (image_agrees x.base (writesDestInfo x) (by rcases x with ⟨s,e,amount,k⟩; cases k <;> rfl)) (saved.region 6 (by decide)) 2 (by decide))))
  let u402 := set u401 6 ((x.base.readU8 (x.account 6 + 3)).toUInt64)
  have path402 : Run _ _ ⟨u402,403,(f476::fs),image x.base (writesDestInfo x)⟩ := path401.snoc (step_load u401 (f476::fs) (image x.base (writesDestInfo x)) _ _ _ _ _ (x.account 6 + 3) ((x.base.readU8 (x.account 6 + 3)).toUInt64) lean_farms_402 (address_add (x.account 6) 0x3 (x.account 6 + 3) (show u401 2 = (x.account 6) from rfl) (rfl)) (congrArg UInt8.toUInt64 (input_flag (image_agrees x.base (writesDestInfo x) (by rcases x with ⟨s,e,amount,k⟩; cases k <;> rfl)) (saved.region 6 (by decide)) 3 (by decide))))
  let u403 := set u402 7 (x.account 6)
  have path403 : Run _ _ ⟨u403,404,(f476::fs),image x.base (writesDestInfo x)⟩ := path402.snoc (step_mov u402 (f476::fs) (image x.base (writesDestInfo x)) _ _ _ _ lean_farms_403 rfl)
  let u404 := set u403 7 (x.account 6 + 8)
  have path404 : Run _ _ ⟨u404,405,(f476::fs),image x.base (writesDestInfo x)⟩ := path403.snoc (addImm 404 7 0x8 (x.account 6 + 8) u403 (f476::fs) (image x.base (writesDestInfo x)) lean_farms_404 (address_add (x.account 6) 0x8 (x.account 6 + 8) (show u403 7 = (x.account 6) from rfl) (rfl)))
  let xs405 := (StackWrite.word 0x200002fb8 (x.account 6 + 8)) :: (writesDestInfo x)
  have path405 : Run _ _ ⟨u404,406,(f476::fs),image x.base xs405⟩ := path404.snoc (step_store u404 (f476::fs) (image x.base (writesDestInfo x)) _ _ _ _ _ 0x200002fb8 (x.account 6 + 8) lean_farms_405 (address_add (0x200002fb8) 0x0 (0x200002fb8) (show u404 1 = (0x200002fb8) from rfl) (UInt64.add_zero _)) rfl)
  let u406 := set u404 7 (x.account 6)
  have path406 : Run _ _ ⟨u406,407,(f476::fs),image x.base xs405⟩ := path405.snoc (step_mov u404 (f476::fs) (image x.base xs405) _ _ _ _ lean_farms_406 rfl)
  let u407 := set u406 7 (x.account 6 + 72)
  have path407 : Run _ _ ⟨u407,408,(f476::fs),image x.base xs405⟩ := path406.snoc (addImm 407 7 0x48 (x.account 6 + 72) u406 (f476::fs) (image x.base xs405) lean_farms_407 (address_add (x.account 6) 0x48 (x.account 6 + 72) (show u406 7 = (x.account 6) from rfl) (rfl)))
  let xs408 := (StackWrite.word 0x200002fc0 (x.account 6 + 72)) :: xs405
  have path408 : Run _ _ ⟨u407,409,(f476::fs),image x.base xs408⟩ := path407.snoc (step_store u407 (f476::fs) (image x.base xs405) _ _ _ _ _ 0x200002fc0 (x.account 6 + 72) lean_farms_408 (address_add (0x200002fb8) 0x8 (0x200002fc0) (show u407 1 = (0x200002fb8) from rfl) (rfl)) rfl)
  let xs409 := (StackWrite.word 0x200002fc8 ((x.base.readU64 (x.account 6 + 80)))) :: xs408
  have path409 : Run _ _ ⟨u407,410,(f476::fs),image x.base xs409⟩ := path408.snoc (step_store u407 (f476::fs) (image x.base xs408) _ _ _ _ _ 0x200002fc8 ((x.base.readU64 (x.account 6 + 80))) lean_farms_409 (address_add (0x200002fb8) 0x10 (0x200002fc8) (show u407 1 = (0x200002fb8) from rfl) (rfl)) rfl)
  let u410 := set u407 3 (x.account 6)
  have path410 : Run _ _ ⟨u410,411,(f476::fs),image x.base xs409⟩ := path409.snoc (step_mov u407 (f476::fs) (image x.base xs409) _ _ _ _ lean_farms_410 rfl)
  let u411 := set u410 3 (x.account 6 + 88)
  have path411 : Run _ _ ⟨u411,412,(f476::fs),image x.base xs409⟩ := path410.snoc (addImm 411 3 0x58 (x.account 6 + 88) u410 (f476::fs) (image x.base xs409) lean_farms_411 (address_add (x.account 6) 0x58 (x.account 6 + 88) (show u410 3 = (x.account 6) from rfl) (rfl)))
  let xs412 := (StackWrite.word 0x200002fd0 (x.account 6 + 88)) :: xs409
  have path412 : Run _ _ ⟨u411,413,(f476::fs),image x.base xs412⟩ := path411.snoc (step_store u411 (f476::fs) (image x.base xs409) _ _ _ _ _ 0x200002fd0 (x.account 6 + 88) lean_farms_412 (address_add (0x200002fb8) 0x18 (0x200002fd0) (show u411 1 = (0x200002fb8) from rfl) (rfl)) rfl)
  let u413 := set u411 2 (x.account 6 + 40)
  have path413 : Run _ _ ⟨u413,414,(f476::fs),image x.base xs412⟩ := path412.snoc (addImm 413 2 0x28 (x.account 6 + 40) u411 (f476::fs) (image x.base xs412) lean_farms_413 (address_add (x.account 6) 0x28 (x.account 6 + 40) (show u411 2 = (x.account 6) from rfl) (rfl)))
  let xs414 := (StackWrite.word 0x200002fd8 (x.account 6 + 40)) :: xs412
  have path414 : Run _ _ ⟨u413,415,(f476::fs),image x.base xs414⟩ := path413.snoc (step_store u413 (f476::fs) (image x.base xs412) _ _ _ _ _ 0x200002fd8 (x.account 6 + 40) lean_farms_414 (address_add (0x200002fb8) 0x20 (0x200002fd8) (show u413 1 = (0x200002fb8) from rfl) (rfl)) rfl)
  let xs415 := (StackWrite.word 0x200002fe0 (0x0)) :: xs414
  have path415 : Run _ _ ⟨u413,416,(f476::fs),image x.base xs415⟩ := path414.snoc (step_store u413 (f476::fs) (image x.base xs414) _ _ _ _ _ 0x200002fe0 (0x0) lean_farms_415 (address_add (0x200002fb8) 0x28 (0x200002fe0) (show u413 1 = (0x200002fb8) from rfl) (rfl)) rfl)
  let xs416 := (StackWrite.byte 0x200002fe8 ((x.base.readU8 (x.account 6 + 1)).toUInt64).toUInt8) :: xs415
  have path416 : Run _ _ ⟨u413,417,(f476::fs),image x.base xs416⟩ := path415.snoc (step_store u413 (f476::fs) (image x.base xs415) _ _ _ _ _ 0x200002fe8 ((x.base.readU8 (x.account 6 + 1)).toUInt64) lean_farms_416 (address_add (0x200002fb8) 0x30 (0x200002fe8) (show u413 1 = (0x200002fb8) from rfl) (rfl)) rfl)
  let xs417 := (StackWrite.byte 0x200002fe9 ((x.base.readU8 (x.account 6 + 2)).toUInt64).toUInt8) :: xs416
  have path417 : Run _ _ ⟨u413,418,(f476::fs),image x.base xs417⟩ := path416.snoc (step_store u413 (f476::fs) (image x.base xs416) _ _ _ _ _ 0x200002fe9 ((x.base.readU8 (x.account 6 + 2)).toUInt64) lean_farms_417 (address_add (0x200002fb8) 0x31 (0x200002fe9) (show u413 1 = (0x200002fb8) from rfl) (rfl)) rfl)
  let xs418 := (StackWrite.byte 0x200002fea ((x.base.readU8 (x.account 6 + 3)).toUInt64).toUInt8) :: xs417
  have path418 : Run _ _ ⟨u413,419,(f476::fs),image x.base xs418⟩ := path417.snoc (step_store u413 (f476::fs) (image x.base xs417) _ _ _ _ _ 0x200002fea ((x.base.readU8 (x.account 6 + 3)).toUInt64) lean_farms_418 (address_add (0x200002fb8) 0x32 (0x200002fea) (show u413 1 = (0x200002fb8) from rfl) (rfl)) rfl)
  let u419 := set u413 0 (0x0)
  have path419 : Run _ _ ⟨u419,420,(f476::fs),image x.base xs418⟩ := path418.snoc (step_mov u413 (f476::fs) (image x.base xs418) _ _ _ _ lean_farms_419 rfl)
  obtain ⟨popped420,exit420,return420,keep420⟩ := pop_result 420 lean_farms_420 u419 f476 fs (image x.base xs418)
  have path420 : Run _ _ ⟨popped420,477,fs,image x.base xs418⟩ := path419.snoc (exit420)
  exact ⟨popped420,fs,path420,stack,⟨return420.trans (show u419 0 = (0x0) from rfl),(keep420.six.trans (show f476.r6 = (x.account 6) from regs.r6)),(keep420.seven.trans (show f476.r7 = (x.route.signers) from regs.r7)),(keep420.eight.trans (show f476.r8 = (x.account 5) from regs.r8)),(keep420.nine.trans (show f476.r9 = (x.account 3) from regs.r9)),(keep420.sp.trans (show f476.r10 = (0x200003000) from regs.r10))⟩⟩
end FarmAudit.Guard.Pay.Invoke
