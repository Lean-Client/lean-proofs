import FarmAudit.StakeTokenEnterTransfer
namespace FarmAudit.Guard.Staking.Token
open LeanSVM Spec Spec.Built FarmSafety

def writesTransferMetas (x : Tx) : List StackWrite :=
  (StackWrite.byte 0x200002f09 (0x1).toUInt8) ::
  (StackWrite.byte 0x200002f08 (0x0).toUInt8) ::
  (StackWrite.word 0x200002f00 (x.account 2 + 8)) ::
  (StackWrite.byte 0x200002ef9 (0x0).toUInt8) ::
  (StackWrite.byte 0x200002ef8 (0x1).toUInt8) ::
  (StackWrite.word 0x200002ef0 (x.account 4 + 8)) ::
  (StackWrite.byte 0x200002ee9 (0x0).toUInt8) ::
  (StackWrite.byte 0x200002ee8 (0x0).toUInt8) ::
  (StackWrite.word 0x200002ee0 (x.account 5 + 8)) ::
  (StackWrite.byte 0x200002ed9 (0x0).toUInt8) ::
  (StackWrite.byte 0x200002ed8 (0x1).toUInt8) ::
  (StackWrite.word 0x200002ed0 (x.account 3 + 8)) ::
  (writesEnterTransfer x)

structure RegsTransferMetas (x : Tx) (r : Nat → UInt64) : Prop where
  r0 : r 0 = 0x200002ff0
  r1 : r 1 = 0x200002f10
  r2 : r 2 = x.account 3
  r3 : r 3 = x.amount
  r4 : r 4 = x.decimals.toUInt64
  r5 : r 5 = 0
  r6 : r 6 = x.account 2
  r7 : r 7 = 0
  r8 : r 8 = x.account 5
  r9 : r 9 = x.account 4
  r10 : r 10 = 0x200003000

theorem traceTransferMetas (x : Tx) (_saved : Region x) (r : Nat → UInt64) (fs : List Frame)
    (regs : RegsEnterTransfer x r) (stack : fs.map Frame.ret = [x.route.callPC+1,168]) :
    ∃ u gs, Run 22 ⟨r,442,fs,image x.base (writesEnterTransfer x)⟩ ⟨u,464,gs,image x.base (writesTransferMetas x)⟩ ∧
      gs.map Frame.ret = [x.route.callPC+1,168] ∧ gs = fs ∧ RegsTransferMetas x u := by
  have beginRun := Run.zero (Mach.mk r 442 fs (image x.base (writesEnterTransfer x)))
  let u442 := set r 2 (x.account 3)
  have path442 : Run _ _ ⟨u442,443,fs,image x.base (writesEnterTransfer x)⟩ := beginRun.snoc (step_mov r fs (image x.base (writesEnterTransfer x)) _ _ _ _ lean_farms_442 regs.r1)
  let u443 := set u442 2 (x.account 3 + 8)
  have path443 : Run _ _ ⟨u443,444,fs,image x.base (writesEnterTransfer x)⟩ := path442.snoc (addImm 443 2 0x8 (x.account 3 + 8) u442 fs (image x.base (writesEnterTransfer x)) lean_farms_443 (address_add (x.account 3) 0x8 (x.account 3 + 8) (show u442 2 = (x.account 3) from rfl) (rfl)))
  let xs444 := (StackWrite.word 0x200002ed0 (x.account 3 + 8)) :: (writesEnterTransfer x)
  have path444 : Run _ _ ⟨u443,445,fs,image x.base xs444⟩ := path443.snoc (step_store u443 fs (image x.base (writesEnterTransfer x)) _ _ _ _ _ 0x200002ed0 (x.account 3 + 8) lean_farms_444 (address_add (0x200003000) 0xfffffffffffffed0 (0x200002ed0) (show u443 10 = (0x200003000) from regs.r10) (rfl)) rfl)
  let xs445 := (StackWrite.byte 0x200002ed8 (0x1).toUInt8) :: xs444
  have path445 : Run _ _ ⟨u443,446,fs,image x.base xs445⟩ := path444.snoc (step_store u443 fs (image x.base xs444) _ _ _ _ _ 0x200002ed8 (0x1) lean_farms_445 (address_add (0x200003000) 0xfffffffffffffed8 (0x200002ed8) (show u443 10 = (0x200003000) from regs.r10) (rfl)) rfl)
  let xs446 := (StackWrite.byte 0x200002ed9 (0x0).toUInt8) :: xs445
  have path446 : Run _ _ ⟨u443,447,fs,image x.base xs446⟩ := path445.snoc (step_store u443 fs (image x.base xs445) _ _ _ _ _ 0x200002ed9 (0x0) lean_farms_446 (address_add (0x200003000) 0xfffffffffffffed9 (0x200002ed9) (show u443 10 = (0x200003000) from regs.r10) (rfl)) rfl)
  let u447 := set u443 2 (x.account 5)
  have path447 : Run _ _ ⟨u447,448,fs,image x.base xs446⟩ := path446.snoc (step_mov u443 fs (image x.base xs446) _ _ _ _ lean_farms_447 regs.r8)
  let u448 := set u447 2 (x.account 5 + 8)
  have path448 : Run _ _ ⟨u448,449,fs,image x.base xs446⟩ := path447.snoc (addImm 448 2 0x8 (x.account 5 + 8) u447 fs (image x.base xs446) lean_farms_448 (address_add (x.account 5) 0x8 (x.account 5 + 8) (show u447 2 = (x.account 5) from rfl) (rfl)))
  let xs449 := (StackWrite.word 0x200002ee0 (x.account 5 + 8)) :: xs446
  have path449 : Run _ _ ⟨u448,450,fs,image x.base xs449⟩ := path448.snoc (step_store u448 fs (image x.base xs446) _ _ _ _ _ 0x200002ee0 (x.account 5 + 8) lean_farms_449 (address_add (0x200003000) 0xfffffffffffffee0 (0x200002ee0) (show u448 10 = (0x200003000) from regs.r10) (rfl)) rfl)
  let xs450 := (StackWrite.byte 0x200002ee8 (0x0).toUInt8) :: xs449
  have path450 : Run _ _ ⟨u448,451,fs,image x.base xs450⟩ := path449.snoc (step_store u448 fs (image x.base xs449) _ _ _ _ _ 0x200002ee8 (0x0) lean_farms_450 (address_add (0x200003000) 0xfffffffffffffee8 (0x200002ee8) (show u448 10 = (0x200003000) from regs.r10) (rfl)) rfl)
  let xs451 := (StackWrite.byte 0x200002ee9 (0x0).toUInt8) :: xs450
  have path451 : Run _ _ ⟨u448,452,fs,image x.base xs451⟩ := path450.snoc (step_store u448 fs (image x.base xs450) _ _ _ _ _ 0x200002ee9 (0x0) lean_farms_451 (address_add (0x200003000) 0xfffffffffffffee9 (0x200002ee9) (show u448 10 = (0x200003000) from regs.r10) (rfl)) rfl)
  let u452 := set u448 2 (x.account 4)
  have path452 : Run _ _ ⟨u452,453,fs,image x.base xs451⟩ := path451.snoc (step_mov u448 fs (image x.base xs451) _ _ _ _ lean_farms_452 regs.r9)
  let u453 := set u452 2 (x.account 4 + 8)
  have path453 : Run _ _ ⟨u453,454,fs,image x.base xs451⟩ := path452.snoc (addImm 453 2 0x8 (x.account 4 + 8) u452 fs (image x.base xs451) lean_farms_453 (address_add (x.account 4) 0x8 (x.account 4 + 8) (show u452 2 = (x.account 4) from rfl) (rfl)))
  let xs454 := (StackWrite.word 0x200002ef0 (x.account 4 + 8)) :: xs451
  have path454 : Run _ _ ⟨u453,455,fs,image x.base xs454⟩ := path453.snoc (step_store u453 fs (image x.base xs451) _ _ _ _ _ 0x200002ef0 (x.account 4 + 8) lean_farms_454 (address_add (0x200003000) 0xfffffffffffffef0 (0x200002ef0) (show u453 10 = (0x200003000) from regs.r10) (rfl)) rfl)
  let xs455 := (StackWrite.byte 0x200002ef8 (0x1).toUInt8) :: xs454
  have path455 : Run _ _ ⟨u453,456,fs,image x.base xs455⟩ := path454.snoc (step_store u453 fs (image x.base xs454) _ _ _ _ _ 0x200002ef8 (0x1) lean_farms_455 (address_add (0x200003000) 0xfffffffffffffef8 (0x200002ef8) (show u453 10 = (0x200003000) from regs.r10) (rfl)) rfl)
  let xs456 := (StackWrite.byte 0x200002ef9 (0x0).toUInt8) :: xs455
  have path456 : Run _ _ ⟨u453,457,fs,image x.base xs456⟩ := path455.snoc (step_store u453 fs (image x.base xs455) _ _ _ _ _ 0x200002ef9 (0x0) lean_farms_456 (address_add (0x200003000) 0xfffffffffffffef9 (0x200002ef9) (show u453 10 = (0x200003000) from regs.r10) (rfl)) rfl)
  let u457 := set u453 2 (x.account 2)
  have path457 : Run _ _ ⟨u457,458,fs,image x.base xs456⟩ := path456.snoc (step_mov u453 fs (image x.base xs456) _ _ _ _ lean_farms_457 regs.r6)
  let u458 := set u457 2 (x.account 2 + 8)
  have path458 : Run _ _ ⟨u458,459,fs,image x.base xs456⟩ := path457.snoc (addImm 458 2 0x8 (x.account 2 + 8) u457 fs (image x.base xs456) lean_farms_458 (address_add (x.account 2) 0x8 (x.account 2 + 8) (show u457 2 = (x.account 2) from rfl) (rfl)))
  let xs459 := (StackWrite.word 0x200002f00 (x.account 2 + 8)) :: xs456
  have path459 : Run _ _ ⟨u458,460,fs,image x.base xs459⟩ := path458.snoc (step_store u458 fs (image x.base xs456) _ _ _ _ _ 0x200002f00 (x.account 2 + 8) lean_farms_459 (address_add (0x200003000) 0xffffffffffffff00 (0x200002f00) (show u458 10 = (0x200003000) from regs.r10) (rfl)) rfl)
  let xs460 := (StackWrite.byte 0x200002f08 (0x0).toUInt8) :: xs459
  have path460 : Run _ _ ⟨u458,461,fs,image x.base xs460⟩ := path459.snoc (step_store u458 fs (image x.base xs459) _ _ _ _ _ 0x200002f08 (0x0) lean_farms_460 (address_add (0x200003000) 0xffffffffffffff08 (0x200002f08) (show u458 10 = (0x200003000) from regs.r10) (rfl)) rfl)
  let xs461 := (StackWrite.byte 0x200002f09 (0x1).toUInt8) :: xs460
  have path461 : Run _ _ ⟨u458,462,fs,image x.base xs461⟩ := path460.snoc (step_store u458 fs (image x.base xs460) _ _ _ _ _ 0x200002f09 (0x1) lean_farms_461 (address_add (0x200003000) 0xffffffffffffff09 (0x200002f09) (show u458 10 = (0x200003000) from regs.r10) (rfl)) rfl)
  let u462 := set u458 2 (x.account 3)
  have path462 : Run _ _ ⟨u462,463,fs,image x.base xs461⟩ := path461.snoc (step_mov u458 fs (image x.base xs461) _ _ _ _ lean_farms_462 regs.r1)
  let u463 := set u462 1 (0x200002f10)
  have path463 : Run _ _ ⟨u463,464,fs,image x.base xs461⟩ := path462.snoc (step_load u462 fs (image x.base xs461) _ _ _ _ _ (0x200002e88) (0x200002f10) lean_farms_463 (address_add (0x200003000) 0xfffffffffffffe88 (0x200002e88) (show u462 10 = (0x200003000) from regs.r10) (rfl)) (image_word x.base 0x200002e88 xs461 (v := (0x200002f10)) rfl))
  exact ⟨u463,fs,path463,stack,rfl,⟨regs.r0,rfl,rfl,regs.r3,regs.r4,regs.r5,regs.r6,regs.r7,regs.r8,regs.r9,regs.r10⟩⟩
end FarmAudit.Guard.Staking.Token
