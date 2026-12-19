import FarmAudit.ExitVector
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

def writesExitSeeds (x : ExitPacket) : List StackWrite :=
  (StackWrite.word 0x200001ff8 (0x3)) ::
  (StackWrite.word 0x200001ff0 (0x200001fc0)) ::
  (StackWrite.word 0x200001fe8 (0x1)) ::
  (StackWrite.word 0x200001fe0 (0x200001fbc)) ::
  (StackWrite.word 0x200001fd8 (0x20)) ::
  (StackWrite.word 0x200001fd0 (x.account 0 + 8)) ::
  (StackWrite.word 0x200001fc8 (0x4)) ::
  (StackWrite.word 0x200001fc0 (0x200001fb8)) ::
  (StackWrite.byte 0x200001fbc (x.bump.toUInt64).toUInt8) ::
  (StackWrite.four 0x200001fb8 (0x6d726166).toUInt32) ::
  (writesExitVector x)

structure RegsExitSeeds (x : ExitPacket) (r : Nat → UInt64) : Prop where
  r0 : r 0 = x.account 6
  r1 : r 1 = x.account 7
  r2 : r 2 = 0x200001f98
  r3 : r 3 = x.amount
  r4 : r 4 = x.decimals.toUInt64
  r5 : r 5 = 0x200001ff0
  r6 : r 6 = 0x200001ff0
  r7 : r 7 = 0x200001fb8
  r8 : r 8 = 0x200001fbc
  r9 : r 9 = x.account 5
  r10 : r 10 = 0x200002000

theorem traceExitSeeds (x : ExitPacket) (saved : SavedPacket x) (r : Nat → UInt64) (fs : List Frame)
    (regs : RegsExitVector x r) (stack : fs.map Frame.ret = [126]) :
    ∃ u gs, Run 21 ⟨r,561,fs,image x.base (writesExitVector x)⟩ ⟨u,582,gs,image x.base (writesExitSeeds x)⟩ ∧
      gs.map Frame.ret = [126] ∧ RegsExitSeeds x u := by
  have beginRun := Run.zero (Mach.mk r 561 fs (image x.base (writesExitVector x)))
  let u561 := set r 7 (0x200002000)
  have path561 : Run _ _ ⟨u561,562,fs,image x.base (writesExitVector x)⟩ := beginRun.snoc (step_mov r fs (image x.base (writesExitVector x)) _ _ _ _ lean_farms_561 regs.r10)
  let u562 := set u561 7 (0x200001fb8)
  have path562 : Run _ _ ⟨u562,563,fs,image x.base (writesExitVector x)⟩ := path561.snoc (addImm 562 7 0xffffffffffffffb8 (0x200001fb8) u561 fs (image x.base (writesExitVector x)) lean_farms_562 (address_add (0x200002000) 0xffffffffffffffb8 (0x200001fb8) (show u561 7 = (0x200002000) from rfl) (rfl)))
  let xs563 := (StackWrite.four 0x200001fb8 (0x6d726166).toUInt32) :: (writesExitVector x)
  have path563 : Run _ _ ⟨u562,564,fs,image x.base xs563⟩ := path562.snoc (step_store u562 fs (image x.base (writesExitVector x)) _ _ _ _ _ 0x200001fb8 (0x6d726166) lean_farms_563 (address_add (0x200002000) 0xffffffffffffffb8 (0x200001fb8) (show u562 10 = (0x200002000) from regs.r10) (rfl)) rfl)
  let u564 := set u562 8 (0x200002000)
  have path564 : Run _ _ ⟨u564,565,fs,image x.base xs563⟩ := path563.snoc (step_mov u562 fs (image x.base xs563) _ _ _ _ lean_farms_564 regs.r10)
  let u565 := set u564 8 (0x200001fbc)
  have path565 : Run _ _ ⟨u565,566,fs,image x.base xs563⟩ := path564.snoc (addImm 565 8 0xffffffffffffffbc (0x200001fbc) u564 fs (image x.base xs563) lean_farms_565 (address_add (0x200002000) 0xffffffffffffffbc (0x200001fbc) (show u564 8 = (0x200002000) from rfl) (rfl)))
  let xs566 := (StackWrite.byte 0x200001fbc (x.bump.toUInt64).toUInt8) :: xs563
  have path566 : Run _ _ ⟨u565,567,fs,image x.base xs566⟩ := path565.snoc (step_store u565 fs (image x.base xs563) _ _ _ _ _ 0x200001fbc (x.bump.toUInt64) lean_farms_566 (address_add (0x200002000) 0xffffffffffffffbc (0x200001fbc) (show u565 10 = (0x200002000) from regs.r10) (rfl)) regs.r1)
  let u567 := set u565 1 (0x200002000)
  have path567 : Run _ _ ⟨u567,568,fs,image x.base xs566⟩ := path566.snoc (step_mov u565 fs (image x.base xs566) _ _ _ _ lean_farms_567 regs.r10)
  let u568 := set u567 1 (0x200001fc0)
  have path568 : Run _ _ ⟨u568,569,fs,image x.base xs566⟩ := path567.snoc (addImm 568 1 0xffffffffffffffc0 (0x200001fc0) u567 fs (image x.base xs566) lean_farms_568 (address_add (0x200002000) 0xffffffffffffffc0 (0x200001fc0) (show u567 1 = (0x200002000) from rfl) (rfl)))
  let xs569 := (StackWrite.word 0x200001fc0 (0x200001fb8)) :: xs566
  have path569 : Run _ _ ⟨u568,570,fs,image x.base xs569⟩ := path568.snoc (step_store u568 fs (image x.base xs566) _ _ _ _ _ 0x200001fc0 (0x200001fb8) lean_farms_569 (address_add (0x200002000) 0xffffffffffffffc0 (0x200001fc0) (show u568 10 = (0x200002000) from regs.r10) (rfl)) rfl)
  let xs570 := (StackWrite.word 0x200001fc8 (0x4)) :: xs569
  have path570 : Run _ _ ⟨u568,571,fs,image x.base xs570⟩ := path569.snoc (step_store u568 fs (image x.base xs569) _ _ _ _ _ 0x200001fc8 (0x4) lean_farms_570 (address_add (0x200002000) 0xffffffffffffffc8 (0x200001fc8) (show u568 10 = (0x200002000) from regs.r10) (rfl)) rfl)
  let u571 := set u568 6 (x.account 0 + 8)
  have path571 : Run _ _ ⟨u571,572,fs,image x.base xs570⟩ := path570.snoc (addImm 571 6 0x8 (x.account 0 + 8) u568 fs (image x.base xs570) lean_farms_571 (address_add (x.account 0) 0x8 (x.account 0 + 8) (show u568 6 = (x.account 0) from regs.r6) (rfl)))
  let xs572 := (StackWrite.word 0x200001fd0 (x.account 0 + 8)) :: xs570
  have path572 : Run _ _ ⟨u571,573,fs,image x.base xs572⟩ := path571.snoc (step_store u571 fs (image x.base xs570) _ _ _ _ _ 0x200001fd0 (x.account 0 + 8) lean_farms_572 (address_add (0x200002000) 0xffffffffffffffd0 (0x200001fd0) (show u571 10 = (0x200002000) from regs.r10) (rfl)) rfl)
  let xs573 := (StackWrite.word 0x200001fd8 (0x20)) :: xs572
  have path573 : Run _ _ ⟨u571,574,fs,image x.base xs573⟩ := path572.snoc (step_store u571 fs (image x.base xs572) _ _ _ _ _ 0x200001fd8 (0x20) lean_farms_573 (address_add (0x200002000) 0xffffffffffffffd8 (0x200001fd8) (show u571 10 = (0x200002000) from regs.r10) (rfl)) rfl)
  let xs574 := (StackWrite.word 0x200001fe0 (0x200001fbc)) :: xs573
  have path574 : Run _ _ ⟨u571,575,fs,image x.base xs574⟩ := path573.snoc (step_store u571 fs (image x.base xs573) _ _ _ _ _ 0x200001fe0 (0x200001fbc) lean_farms_574 (address_add (0x200002000) 0xffffffffffffffe0 (0x200001fe0) (show u571 10 = (0x200002000) from regs.r10) (rfl)) rfl)
  let xs575 := (StackWrite.word 0x200001fe8 (0x1)) :: xs574
  have path575 : Run _ _ ⟨u571,576,fs,image x.base xs575⟩ := path574.snoc (step_store u571 fs (image x.base xs574) _ _ _ _ _ 0x200001fe8 (0x1) lean_farms_575 (address_add (0x200002000) 0xffffffffffffffe8 (0x200001fe8) (show u571 10 = (0x200002000) from regs.r10) (rfl)) rfl)
  let u576 := set u571 6 (0x200002000)
  have path576 : Run _ _ ⟨u576,577,fs,image x.base xs575⟩ := path575.snoc (step_mov u571 fs (image x.base xs575) _ _ _ _ lean_farms_576 regs.r10)
  let u577 := set u576 6 (0x200001ff0)
  have path577 : Run _ _ ⟨u577,578,fs,image x.base xs575⟩ := path576.snoc (addImm 577 6 0xfffffffffffffff0 (0x200001ff0) u576 fs (image x.base xs575) lean_farms_577 (address_add (0x200002000) 0xfffffffffffffff0 (0x200001ff0) (show u576 6 = (0x200002000) from rfl) (rfl)))
  let xs578 := (StackWrite.word 0x200001ff0 (0x200001fc0)) :: xs575
  have path578 : Run _ _ ⟨u577,579,fs,image x.base xs578⟩ := path577.snoc (step_store u577 fs (image x.base xs575) _ _ _ _ _ 0x200001ff0 (0x200001fc0) lean_farms_578 (address_add (0x200002000) 0xfffffffffffffff0 (0x200001ff0) (show u577 10 = (0x200002000) from regs.r10) (rfl)) rfl)
  let xs579 := (StackWrite.word 0x200001ff8 (0x3)) :: xs578
  have path579 : Run _ _ ⟨u577,580,fs,image x.base xs579⟩ := path578.snoc (step_store u577 fs (image x.base xs578) _ _ _ _ _ 0x200001ff8 (0x3) lean_farms_579 (address_add (0x200002000) 0xfffffffffffffff8 (0x200001ff8) (show u577 10 = (0x200002000) from regs.r10) (rfl)) rfl)
  let u580 := set u577 1 (x.account 7)
  have path580 : Run _ _ ⟨u580,581,fs,image x.base xs579⟩ := path579.snoc (step_load u577 fs (image x.base xs579) _ _ _ _ _ (0x200001f78) (x.account 7) lean_farms_580 (address_add (0x200002000) 0xffffffffffffff78 (0x200001f78) (show u577 10 = (0x200002000) from regs.r10) (rfl)) ((image_word x.base 0x200001f78 xs579 (v := x.base.readU64 0x200001f78) rfl).trans saved.token))
  let u581 := set u580 5 (0x200001ff0)
  have path581 : Run _ _ ⟨u581,582,fs,image x.base xs579⟩ := path580.snoc (step_mov u580 fs (image x.base xs579) _ _ _ _ lean_farms_581 rfl)
  exact ⟨u581,fs,path581,stack,⟨regs.r0,rfl,regs.r2,regs.r3,regs.r4,rfl,rfl,rfl,rfl,regs.r9,regs.r10⟩⟩
end FarmAudit
