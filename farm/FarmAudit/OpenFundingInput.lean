import FarmAudit.OpenInitializeRecord
namespace FarmAudit.Guard.Opening.Funding
open LeanSVM Spec Spec.Built FarmSafety Parser

structure Tx where
  initial : SvmState
  base : SvmState

abbrev Tx.account (x : Tx) := entry x.initial
abbrev Tx.amount (x : Tx) := product x.initial
abbrev Tx.decimals (x : Tx) := x.initial.readU8 (x.account 4+132)

def callerWrites (x : Tx) : List StackWrite :=
  [.word 0x200001fd0 (x.account 1), .word 0x200001fc8 (x.account 3),
   .word 0x200001fc0 (x.account 4), .word 0x200001fb8 (x.account 2)]

structure CallRegs (x : Tx) (r : Nat → UInt64) : Prop where
  r1 : r 1 = x.account 6
  r2 : r 2 = 0x200001fb8
  r3 : r 3 = x.amount
  r4 : r 4 = x.decimals.toUInt64
  r5 : r 5 = 0
  r10 : r 10 = 0x200002000

structure Region (x : Tx) : Prop where
  region : ∀ i < 8, InRegion (x.account i)

end FarmAudit.Guard.Opening.Funding
