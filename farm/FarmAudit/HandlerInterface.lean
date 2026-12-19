import FarmAudit.ParserPacket
namespace FarmAudit.Parser
open LeanSVM Spec Spec.Built FarmSafety

def FarmOp.handler : FarmOp → Nat | .openFarm => 1736 | .stake => 1212 | .claim => 774 | .exit => 502
def FarmOp.returnPC : FarmOp → Nat | .openFarm => 191 | .stake => 168 | .claim => 147 | .exit => 126

/-- The stack part of the ABI, in increasing address order. -/
def stackArgs (op : FarmOp) (s t : SvmState) : Prop :=
  let w := t.readU64
  let pid := dataPtr s + dataLen s
  match op with
  | .openFarm => w 0x200000fd0 = entry s 4 ∧ w 0x200000fd8 = entry s 5 ∧
      w 0x200000fe0 = entry s 6 ∧ w 0x200000fe8 = entry s 7 ∧
      w 0x200000ff0 = pid ∧ w 0x200000ff8 = dataPtr s
  | .stake => w 0x200000fd8 = entry s 4 ∧ w 0x200000fe0 = entry s 5 ∧
      w 0x200000fe8 = entry s 7 ∧ w 0x200000ff0 = pid ∧
      w 0x200000ff8 = s.readU64 (dataPtr s+1)
  | .claim | .exit => w 0x200000fd8 = entry s 4 ∧ w 0x200000fe0 = entry s 5 ∧
      w 0x200000fe8 = entry s 6 ∧ w 0x200000ff0 = entry s 7 ∧ w 0x200000ff8 = pid

structure HandlerABI (op : FarmOp) (s : SvmState) (m : Mach) : Prop where
  pc : m.pc = op.handler
  stack : m.frames.map Frame.ret = [op.returnPC]
  arg1 : m.reg 1 = entry s 0
  arg2 : m.reg 2 = entry s 1
  arg3 : m.reg 3 = entry s 2
  arg4 : m.reg 4 = entry s 3
  blockPtr : m.reg 5 = (if op = .openFarm then 0x200000fd0 else 0x200000fd8)
  sp : m.reg 10 = 0x200002000
  extra : stackArgs op s m.env
  inputs : InputAgrees s m.env

theorem extra_ix_word (laid : InputLaidOut s) (agree : InputAgrees s e) :
    e.readU64 (dataPtr s+1) = s.readU64 (dataPtr s+1) := by
  have rg : InRegion (entry s (count s)) := (laid.2 _ (Nat.le_refl _)).1
  have eq := input_word agree rg 9 (by decide)
  simpa only [dataPtr,UInt64.add_assoc,show (8+1 : UInt64) = 9 by decide] using eq
end FarmAudit.Parser
