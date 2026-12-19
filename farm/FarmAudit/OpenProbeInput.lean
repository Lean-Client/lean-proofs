import FarmAudit.OpenFundedBalances
namespace FarmAudit.Guard.Opening.Probe
open LeanSVM Spec Spec.Built FarmSafety Parser
structure Tx where
  initial : SvmState
  base : SvmState

abbrev Tx.account (x : Tx) := entry x.initial
abbrev Tx.amount (_x : Tx) : UInt64 := 0
abbrev Tx.bump (x : Tx) := x.initial.readU8 (dataPtr x.initial+1)
abbrev Tx.decimals (x : Tx) := x.initial.readU8 (x.account 4+132)

def callerWrites (x : Tx) : List StackWrite :=
  [.word 0x200001fb0 3, .word 0x200001fa8 0x200001f78,
   .word 0x200001fa0 1, .word 0x200001f98 0x200001f74,
   .word 0x200001f90 32, .word 0x200001f88 (x.account 0+8),
   .word 0x200001f80 4, .word 0x200001f78 0x200001f70,
   .byte 0x200001f74 x.bump, .four 0x200001f70 0x6d726166,
   .word 0x200001f68 (x.account 5), .word 0x200001f60 (x.account 2),
   .word 0x200001f58 (x.account 4), .word 0x200001f50 (x.account 3)]

structure CallRegs (x : Tx) (r : Nat → UInt64) : Prop where
  r1 : r 1 = x.account 6
  r2 : r 2 = 0x200001f50
  r3 : r 3 = x.amount
  r4 : r 4 = x.decimals.toUInt64
  r5 : r 5 = 0x200001fa8
  r10 : r 10 = 0x200002000

structure Region (x : Tx) : Prop where
  region : ∀ i < 8, InRegion (x.account i)

end FarmAudit.Guard.Opening.Probe
