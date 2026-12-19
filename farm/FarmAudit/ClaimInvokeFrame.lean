import FarmAudit.ClaimAuthorityInfo
namespace FarmAudit.Guard.Pay.Invoke
open LeanSVM Spec Spec.Built FarmSafety

def writesInvokeFrame (x : Tx) : List StackWrite :=
  (StackWrite.word 0x200002ec8 (0xa)) ::
  (StackWrite.word 0x200002ec0 (0x200002ff0)) ::
  (StackWrite.word 0x200002eb8 (0x4)) ::
  (StackWrite.word 0x200002eb0 (0x200002ed0)) ::
  (StackWrite.word 0x200002ea8 (x.account 7 + 8)) ::
  (writesAuthorityInfo x)

structure RegsInvokeFrame (x : Tx) (r : Nat → UInt64) : Prop where
  r0 : r 0 = 0x200002ff0
  r1 : r 1 = 0x200002ea8
  r2 : r 2 = 0x200002f10
  r3 : r 3 = 0x4
  r4 : r 4 = x.route.signers
  r5 : r 5 = 0x1
  r6 : r 6 = x.account 6
  r7 : r 7 = x.route.signers
  r8 : r 8 = x.account 5
  r9 : r 9 = x.account 3
  r10 : r 10 = 0x200003000

theorem traceInvokeFrame (x : Tx) (_saved : Region x) (r : Nat → UInt64) (fs : List Frame)
    (regs : RegsAuthorityInfo x r) (stack : fs.map Frame.ret = [x.route.ret, 147]) :
    ∃ u gs, Run 17 ⟨r,477,fs,image x.base (writesAuthorityInfo x)⟩ ⟨u,495,gs,image x.base (writesInvokeFrame x)⟩ ∧
      gs.map Frame.ret = [x.route.ret, 147] ∧ RegsInvokeFrame x u := by
  have beginRun := Run.zero (Mach.mk r 477 fs (image x.base (writesAuthorityInfo x)))
  let u477 := set r 1 (x.account 7)
  have path477 : Run _ _ ⟨u477,478,fs,image x.base (writesAuthorityInfo x)⟩ := beginRun.snoc (step_load r fs (image x.base (writesAuthorityInfo x)) _ _ _ _ _ (0x200002ea0) (x.account 7) lean_farms_477 (address_add (0x200003000) 0xfffffffffffffea0 (0x200002ea0) (show r 10 = (0x200003000) from regs.r10) (rfl)) (image_word x.base 0x200002ea0 (writesAuthorityInfo x) (v := (x.account 7)) rfl))
  let u478 := set u477 1 (x.account 7 + 8)
  have path478 : Run _ _ ⟨u478,479,fs,image x.base (writesAuthorityInfo x)⟩ := path477.snoc (addImm 478 1 0x8 (x.account 7 + 8) u477 fs (image x.base (writesAuthorityInfo x)) lean_farms_478 (address_add (x.account 7) 0x8 (x.account 7 + 8) (show u477 1 = (x.account 7) from rfl) (rfl)))
  let xs479 := (StackWrite.word 0x200002ea8 (x.account 7 + 8)) :: (writesAuthorityInfo x)
  have path479 : Run _ _ ⟨u478,480,fs,image x.base xs479⟩ := path478.snoc (step_store u478 fs (image x.base (writesAuthorityInfo x)) _ _ _ _ _ 0x200002ea8 (x.account 7 + 8) lean_farms_479 (address_add (0x200003000) 0xfffffffffffffea8 (0x200002ea8) (show u478 10 = (0x200003000) from regs.r10) (rfl)) rfl)
  let u480 := set u478 0 (0x200002ed0)
  have path480 : Run _ _ ⟨u480,481,fs,image x.base xs479⟩ := path479.snoc (step_load u478 fs (image x.base xs479) _ _ _ _ _ (0x200002e90) (0x200002ed0) lean_farms_480 (address_add (0x200003000) 0xfffffffffffffe90 (0x200002e90) (show u478 10 = (0x200003000) from regs.r10) (rfl)) (image_word x.base 0x200002e90 xs479 (v := (0x200002ed0)) rfl))
  let xs481 := (StackWrite.word 0x200002eb0 (0x200002ed0)) :: xs479
  have path481 : Run _ _ ⟨u480,482,fs,image x.base xs481⟩ := path480.snoc (step_store u480 fs (image x.base xs479) _ _ _ _ _ 0x200002eb0 (0x200002ed0) lean_farms_481 (address_add (0x200003000) 0xfffffffffffffeb0 (0x200002eb0) (show u480 10 = (0x200003000) from regs.r10) (rfl)) rfl)
  let xs482 := (StackWrite.word 0x200002eb8 (0x4)) :: xs481
  have path482 : Run _ _ ⟨u480,483,fs,image x.base xs482⟩ := path481.snoc (step_store u480 fs (image x.base xs481) _ _ _ _ _ 0x200002eb8 (0x4) lean_farms_482 (address_add (0x200003000) 0xfffffffffffffeb8 (0x200002eb8) (show u480 10 = (0x200003000) from regs.r10) (rfl)) rfl)
  let u483 := set u480 0 (0x200002ff0)
  have path483 : Run _ _ ⟨u483,484,fs,image x.base xs482⟩ := path482.snoc (step_load u480 fs (image x.base xs482) _ _ _ _ _ (0x200002e80) (0x200002ff0) lean_farms_483 (address_add (0x200003000) 0xfffffffffffffe80 (0x200002e80) (show u480 10 = (0x200003000) from regs.r10) (rfl)) (image_word x.base 0x200002e80 xs482 (v := (0x200002ff0)) rfl))
  let xs484 := (StackWrite.word 0x200002ec0 (0x200002ff0)) :: xs482
  have path484 : Run _ _ ⟨u483,485,fs,image x.base xs484⟩ := path483.snoc (step_store u483 fs (image x.base xs482) _ _ _ _ _ 0x200002ec0 (0x200002ff0) lean_farms_484 (address_add (0x200003000) 0xfffffffffffffec0 (0x200002ec0) (show u483 10 = (0x200003000) from regs.r10) (rfl)) rfl)
  let xs485 := (StackWrite.word 0x200002ec8 (0xa)) :: xs484
  have path485 : Run _ _ ⟨u483,486,fs,image x.base xs485⟩ := path484.snoc (step_store u483 fs (image x.base xs484) _ _ _ _ _ 0x200002ec8 (0xa) lean_farms_485 (address_add (0x200003000) 0xfffffffffffffec8 (0x200002ec8) (show u483 10 = (0x200003000) from regs.r10) (rfl)) rfl)
  have skip : jumpTaken 16 (u483 7) 0 = false := by rw [(show u483 7 = (x.route.signers) from regs.r7)]; rcases x with ⟨s,e,a,k⟩; cases k <;> rfl
  have path486 : Run _ _ ⟨u483,487,fs,image x.base xs485⟩ := path485.snoc (by simp only [step,lean_farms_486,Src.get,ite_true,skip,Bool.false_eq_true,ite_false])
  let u487 := set u483 1 (0x1)
  have path487 : Run _ _ ⟨u487,488,fs,image x.base xs485⟩ := path486.snoc (step_mov u483 fs (image x.base xs485) _ _ _ _ lean_farms_487 rfl)
  have path488 : Run _ _ ⟨u487,490,fs,image x.base xs485⟩ := path487.snoc (by simp only [step,lean_farms_488])
  let u490 := set u487 2 (0x200002f10)
  have path490 : Run _ _ ⟨u490,491,fs,image x.base xs485⟩ := path488.snoc (step_load u487 fs (image x.base xs485) _ _ _ _ _ (0x200002e88) (0x200002f10) lean_farms_490 (address_add (0x200003000) 0xfffffffffffffe88 (0x200002e88) (show u487 10 = (0x200003000) from regs.r10) (rfl)) (image_word x.base 0x200002e88 xs485 (v := (0x200002f10)) rfl))
  let u491 := set u490 3 (0x4)
  have path491 : Run _ _ ⟨u491,492,fs,image x.base xs485⟩ := path490.snoc (step_mov u490 fs (image x.base xs485) _ _ _ _ lean_farms_491 rfl)
  let u492 := set u491 4 (x.route.signers)
  have path492 : Run _ _ ⟨u492,493,fs,image x.base xs485⟩ := path491.snoc (step_mov u491 fs (image x.base xs485) _ _ _ _ lean_farms_492 regs.r7)
  let u493 := set u492 5 (0x1)
  have path493 : Run _ _ ⟨u493,494,fs,image x.base xs485⟩ := path492.snoc (step_mov u492 fs (image x.base xs485) _ _ _ _ lean_farms_493 rfl)
  let u494 := set u493 1 (0x200002ea8)
  have path494 : Run _ _ ⟨u494,495,fs,image x.base xs485⟩ := path493.snoc (step_load u493 fs (image x.base xs485) _ _ _ _ _ (0x200002e98) (0x200002ea8) lean_farms_494 (address_add (0x200003000) 0xfffffffffffffe98 (0x200002e98) (show u493 10 = (0x200003000) from regs.r10) (rfl)) (image_word x.base 0x200002e98 xs485 (v := (0x200002ea8)) rfl))
  exact ⟨u494,fs,path494,stack,⟨rfl,rfl,rfl,rfl,rfl,rfl,regs.r6,regs.r7,regs.r8,regs.r9,regs.r10⟩⟩
end FarmAudit.Guard.Pay.Invoke
