import FarmAudit.ClaimTransferData
namespace FarmAudit.Guard.Pay.Invoke
open LeanSVM Spec Spec.Built FarmSafety Parser

inductive Route | at921 | at994 | at1055 | at1119
structure Tx where
  initial : SvmState
  base : SvmState
  amount : UInt64
  route : Route
abbrev Tx.account (x : Tx) := entry x.initial
abbrev Tx.bump (x : Tx) := x.initial.readU8 (x.account 0+96)
abbrev Tx.decimals (x : Tx) := x.initial.readU8 (x.account 5+132)
def Route.ret : Route → Nat
  | .at921 => 958
  | .at994 => 1031
  | .at1055 => 1092
  | .at1119 => 1153
def Route.signers : Route → UInt64
  | .at921 => 0x200001f50
  | .at994 => 0x200001f50
  | .at1055 => 0x200001fc0
  | .at1119 => 0x200001fc0
def Route.vector : Route → UInt64
  | .at921 => 0x200001ef8
  | .at994 => 0x200001ef8
  | .at1055 => 0x200001f68
  | .at1119 => 0x200001f68

structure Region (x : Tx) : Prop where
  region : ∀ i < 8, InRegion (x.account i)
def prefix921 (x : Tx) : List StackWrite :=
  (StackWrite.word 0x200001f58 (0x3)) ::
  (StackWrite.word 0x200001f50 (0x200001f20)) ::
  (StackWrite.word 0x200001f48 (0x1)) ::
  (StackWrite.word 0x200001f40 (0x200001f1c)) ::
  (StackWrite.word 0x200001f38 (0x20)) ::
  (StackWrite.word 0x200001f30 (x.account 0 + 8)) ::
  (StackWrite.word 0x200001f28 (0x4)) ::
  (StackWrite.word 0x200001f20 (0x200001f18)) ::
  (StackWrite.byte 0x200001f1c ((x.initial.readU8 (x.account 0 + 96)).toUInt64).toUInt8) ::
  (StackWrite.four 0x200001f18 (0x6d726166).toUInt32) ::
  (StackWrite.word 0x200001f10 (x.account 6)) ::
  (StackWrite.word 0x200001f08 (x.account 3)) ::
  (StackWrite.word 0x200001f00 (x.account 5)) ::
  (StackWrite.word 0x200001ef8 (x.account 4)) ::
  (StackWrite.word 0x200001e88 (0x200001ef8)) ::
  []
def prefix994 (x : Tx) : List StackWrite :=
  (StackWrite.word 0x200001f58 (0x3)) ::
  (StackWrite.word 0x200001f50 (0x200001f20)) ::
  (StackWrite.word 0x200001f48 (0x1)) ::
  (StackWrite.word 0x200001f40 (0x200001f1c)) ::
  (StackWrite.word 0x200001f38 (0x20)) ::
  (StackWrite.word 0x200001f30 (x.account 0 + 8)) ::
  (StackWrite.word 0x200001f28 (0x4)) ::
  (StackWrite.word 0x200001f20 (0x200001f18)) ::
  (StackWrite.byte 0x200001f1c ((x.initial.readU8 (x.account 0 + 96)).toUInt64).toUInt8) ::
  (StackWrite.four 0x200001f18 (0x6d726166).toUInt32) ::
  (StackWrite.word 0x200001f10 (x.account 6)) ::
  (StackWrite.word 0x200001f08 (x.account 3)) ::
  (StackWrite.word 0x200001f00 (x.account 5)) ::
  (StackWrite.word 0x200001ef8 (x.account 4)) ::
  (StackWrite.word 0x200001ea8 (0x200001ef8)) ::
  []
def prefix1055 (x : Tx) : List StackWrite :=
  (StackWrite.word 0x200001fc8 (0x3)) ::
  (StackWrite.word 0x200001fc0 (0x200001f90)) ::
  (StackWrite.word 0x200001fb8 (0x1)) ::
  (StackWrite.word 0x200001fb0 (0x200001f8c)) ::
  (StackWrite.word 0x200001fa8 (0x20)) ::
  (StackWrite.word 0x200001fa0 (x.account 0 + 8)) ::
  (StackWrite.word 0x200001f98 (0x4)) ::
  (StackWrite.word 0x200001f90 (0x200001f88)) ::
  (StackWrite.byte 0x200001f8c ((x.initial.readU8 (x.account 0 + 96)).toUInt64).toUInt8) ::
  (StackWrite.four 0x200001f88 (0x6d726166).toUInt32) ::
  (StackWrite.word 0x200001f80 (x.account 6)) ::
  (StackWrite.word 0x200001f78 (x.account 3)) ::
  (StackWrite.word 0x200001f70 (x.account 5)) ::
  (StackWrite.word 0x200001f68 (x.account 4)) ::
  (StackWrite.word 0x200001e98 (0x200001f68)) ::
  []
def prefix1119 (x : Tx) : List StackWrite :=
  (StackWrite.word 0x200001fc8 (0x3)) ::
  (StackWrite.word 0x200001fc0 (0x200001f90)) ::
  (StackWrite.word 0x200001fb8 (0x1)) ::
  (StackWrite.word 0x200001fb0 (0x200001f8c)) ::
  (StackWrite.word 0x200001fa8 (0x20)) ::
  (StackWrite.word 0x200001fa0 (x.account 0 + 8)) ::
  (StackWrite.word 0x200001f98 (0x4)) ::
  (StackWrite.word 0x200001f90 (0x200001f88)) ::
  (StackWrite.byte 0x200001f8c ((x.initial.readU8 (x.account 0 + 96)).toUInt64).toUInt8) ::
  (StackWrite.four 0x200001f88 (0x6d726166).toUInt32) ::
  (StackWrite.word 0x200001f80 (x.account 6)) ::
  (StackWrite.word 0x200001f78 (x.account 3)) ::
  (StackWrite.word 0x200001f70 (x.account 5)) ::
  (StackWrite.word 0x200001f68 (x.account 4)) ::
  []
def callerWrites (x : Tx) : List StackWrite := match x.route with
  | .at921 => prefix921 x
  | .at994 => prefix994 x
  | .at1055 => prefix1055 x
  | .at1119 => prefix1119 x
def writesEnterTransfer (x : Tx) : List StackWrite :=
  (StackWrite.byte 0x200002ff9 (x.decimals.toUInt64).toUInt8) ::
  (StackWrite.word 0x200002ff1 (x.amount)) ::
  (StackWrite.byte 0x200002ff0 (0xc).toUInt8) ::
  (StackWrite.word 0x200002e80 (0x200002ff0)) ::
  (StackWrite.word 0x200002e88 (0x200002f10)) ::
  (StackWrite.word 0x200002e90 (0x200002ed0)) ::
  (StackWrite.word 0x200002e98 (0x200002ea8)) ::
  (StackWrite.word 0x200002ea0 (x.account 7)) ::
  (callerWrites x)

structure RegsEnterTransfer (x : Tx) (r : Nat → UInt64) : Prop where
  r0 : r 0 = 0x200002ff0
  r1 : r 1 = x.account 4
  r2 : r 2 = x.route.vector
  r3 : r 3 = x.amount
  r4 : r 4 = x.decimals.toUInt64
  r5 : r 5 = x.route.signers
  r6 : r 6 = x.account 6
  r7 : r 7 = x.route.signers
  r8 : r 8 = x.account 5
  r9 : r 9 = x.account 3
  r10 : r 10 = 0x200003000

end FarmAudit.Guard.Pay.Invoke
