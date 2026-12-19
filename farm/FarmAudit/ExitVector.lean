import FarmAudit.CpiInputs
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

def writesExitVector (x : ExitPacket) : List StackWrite :=
  (StackWrite.word 0x200001fb0 (x.account 6)) ::
  (StackWrite.word 0x200001fa8 (x.account 3)) ::
  (StackWrite.word 0x200001fa0 (x.account 5)) ::
  (StackWrite.word 0x200001f98 (x.account 4)) ::
  []

structure RegsExitVector (x : ExitPacket) (r : Nat → UInt64) : Prop where
  r0 : r 0 = x.account 6
  r1 : r 1 = x.bump.toUInt64
  r2 : r 2 = 0x200001f98
  r3 : r 3 = x.amount
  r4 : r 4 = x.decimals.toUInt64
  r6 : r 6 = x.account 0
  r9 : r 9 = x.account 5
  r10 : r 10 = 0x200002000

theorem traceExitVector (x : ExitPacket) (saved : SavedPacket x) (r : Nat → UInt64) (fs : List Frame)
    (regs : PacketRegs x r) (stack : fs.map Frame.ret = [126]) :
    ∃ u gs, Run 9 ⟨r,552,fs,image x.base []⟩ ⟨u,561,gs,image x.base (writesExitVector x)⟩ ∧
      gs.map Frame.ret = [126] ∧ RegsExitVector x u := by
  have beginRun := Run.zero (Mach.mk r 552 fs (image x.base []))
  let u552 := set r 2 (0x200002000)
  have path552 : Run _ _ ⟨u552,553,fs,image x.base []⟩ := beginRun.snoc (step_mov r fs (image x.base []) _ _ _ _ lean_farms_552 regs.sp)
  let u553 := set u552 2 (0x200001f98)
  have path553 : Run _ _ ⟨u553,554,fs,image x.base []⟩ := path552.snoc (addImm 553 2 0xffffffffffffff98 (0x200001f98) u552 fs (image x.base []) lean_farms_553 (address_add (0x200002000) 0xffffffffffffff98 (0x200001f98) (show u552 2 = (0x200002000) from rfl) (rfl)))
  let u554 := set u553 0 (x.account 4)
  have path554 : Run _ _ ⟨u554,555,fs,image x.base []⟩ := path553.snoc (step_load u553 fs (image x.base []) _ _ _ _ _ (0x200001f70) (x.account 4) lean_farms_554 (address_add (0x200002000) 0xffffffffffffff70 (0x200001f70) (show u553 10 = (0x200002000) from regs.sp) (rfl)) ((image_word x.base 0x200001f70 [] (v := x.base.readU64 0x200001f70) rfl).trans saved.vault))
  let xs555 := (StackWrite.word 0x200001f98 (x.account 4)) :: []
  have path555 : Run _ _ ⟨u554,556,fs,image x.base xs555⟩ := path554.snoc (step_store u554 fs (image x.base []) _ _ _ _ _ 0x200001f98 (x.account 4) lean_farms_555 (address_add (0x200002000) 0xffffffffffffff98 (0x200001f98) (show u554 10 = (0x200002000) from regs.sp) (rfl)) rfl)
  let xs556 := (StackWrite.word 0x200001fa0 (x.account 5)) :: xs555
  have path556 : Run _ _ ⟨u554,557,fs,image x.base xs556⟩ := path555.snoc (step_store u554 fs (image x.base xs555) _ _ _ _ _ 0x200001fa0 (x.account 5) lean_farms_556 (address_add (0x200002000) 0xffffffffffffffa0 (0x200001fa0) (show u554 10 = (0x200002000) from regs.sp) (rfl)) regs.mint)
  let u557 := set u554 0 (x.account 3)
  have path557 : Run _ _ ⟨u557,558,fs,image x.base xs556⟩ := path556.snoc (step_load u554 fs (image x.base xs556) _ _ _ _ _ (0x200001f88) (x.account 3) lean_farms_557 (address_add (0x200002000) 0xffffffffffffff88 (0x200001f88) (show u554 10 = (0x200002000) from regs.sp) (rfl)) ((image_word x.base 0x200001f88 xs556 (v := x.base.readU64 0x200001f88) rfl).trans saved.dest))
  let xs558 := (StackWrite.word 0x200001fa8 (x.account 3)) :: xs556
  have path558 : Run _ _ ⟨u557,559,fs,image x.base xs558⟩ := path557.snoc (step_store u557 fs (image x.base xs556) _ _ _ _ _ 0x200001fa8 (x.account 3) lean_farms_558 (address_add (0x200002000) 0xffffffffffffffa8 (0x200001fa8) (show u557 10 = (0x200002000) from regs.sp) (rfl)) rfl)
  let u559 := set u557 0 (x.account 6)
  have path559 : Run _ _ ⟨u559,560,fs,image x.base xs558⟩ := path558.snoc (step_load u557 fs (image x.base xs558) _ _ _ _ _ (0x200001f80) (x.account 6) lean_farms_559 (address_add (0x200002000) 0xffffffffffffff80 (0x200001f80) (show u557 10 = (0x200002000) from regs.sp) (rfl)) ((image_word x.base 0x200001f80 xs558 (v := x.base.readU64 0x200001f80) rfl).trans saved.auth))
  let xs560 := (StackWrite.word 0x200001fb0 (x.account 6)) :: xs558
  have path560 : Run _ _ ⟨u559,561,fs,image x.base xs560⟩ := path559.snoc (step_store u559 fs (image x.base xs558) _ _ _ _ _ 0x200001fb0 (x.account 6) lean_farms_560 (address_add (0x200002000) 0xffffffffffffffb0 (0x200001fb0) (show u559 10 = (0x200002000) from regs.sp) (rfl)) rfl)
  exact ⟨u559,fs,path560,stack,⟨rfl,regs.bump,rfl,regs.amount,regs.decimals,regs.farm,regs.mint,regs.sp⟩⟩
end FarmAudit
