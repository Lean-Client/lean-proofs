import FarmAudit.GuardSemantics
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser

def beforeCheck : FarmOp → Nat | .openFarm => 1751 | .claim => 791 | .stake => 1228 | .exit => 517
def afterCheck : FarmOp → Nat | .openFarm => 1773 | .claim => 794 | .stake => 1231 | .exit => 520

/-- Live callee-saved registers and spill slots at the first account check. -/
def Saved (op : FarmOp) (s e : SvmState) (a b c d : UInt64) : Prop :=
  let ix := dataPtr s
  let pid := ix + dataLen s
  let w := e.readU64
  let k := entry s
  a = k 0 ∧ match op with
  | .openFarm => d = k 3 ∧ c = k 7 ∧ w 0x200001f48 = k 1 ∧ w 0x200001f30 = k 2 ∧
      w 0x200001f28 = k 4 ∧ w 0x200001f40 = k 5 ∧ w 0x200001f38 = k 6 ∧ w 0x200001f18 = ix
  | .claim => b = k 1 ∧ w 0x200001ef0 = k 2 ∧ w 0x200001ee8 = k 3 ∧ w 0x200001ec8 = k 4 ∧
      w 0x200001eb8 = k 5 ∧ w 0x200001ee0 = k 6 ∧ w 0x200001ed8 = k 7 ∧ w 0x200001ed0 = pid
  | .stake => b = k 1 ∧ c = k 2 ∧ d = s.readU64 (ix+1) ∧ w 0x200001f68 = k 3 ∧
      w 0x200001f88 = k 4 ∧ w 0x200001f80 = k 5 ∧ w 0x200001f78 = k 7 ∧ w 0x200001f70 = pid
  | .exit => b = k 1 ∧ c = pid ∧ d = k 5 ∧ w 0x200001f90 = k 2 ∧ w 0x200001f88 = k 3 ∧
      w 0x200001f70 = k 4 ∧ w 0x200001f80 = k 6 ∧ w 0x200001f78 = k 7

structure Before (op : FarmOp) (s : SvmState) (m : Mach) : Prop where
  pc : m.pc = beforeCheck op
  frames : m.frames.map Frame.ret = [op.returnPC]
  farm : op ≠ .openFarm → m.reg 1 = entry s 0
  program : m.reg 2 = dataPtr s + dataLen s
  sp : m.reg 10 = 0x200002000
  saved : Saved op s m.env (m.reg 6) (m.reg 7) (m.reg 8) (m.reg 9)
  inputs : InputAgrees s m.env
end FarmAudit.Guard
