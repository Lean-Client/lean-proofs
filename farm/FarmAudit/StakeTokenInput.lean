import FarmAudit.StakeTransferVectorRead
namespace FarmAudit.Guard.Staking.Token
open LeanSVM Spec Spec.Built FarmSafety Parser

structure Tx where
  initial : SvmState
  base : SvmState
  route : Route

abbrev Tx.account (x : Tx) := entry x.initial
abbrev Tx.amount (x : Tx) := deposit x.initial
abbrev Tx.decimals (x : Tx) := x.initial.readU8 (x.account 5+132)

structure Region (x : Tx) : Prop where
  region : ∀ i < 8, InRegion (x.account i)

structure Args (x : Tx) (r : Nat → UInt64) : Prop where
  r1 : r 1 = x.account 7
  r2 : r 2 = x.route.vector
  r3 : r 3 = x.amount
  r4 : r 4 = x.decimals.toUInt64
  r5 : r 5 = 0
  r10 : r 10 = 0x200003000

structure Vector (x : Tx) : Prop where
  src : x.base.readU64 x.route.vector = x.account 3
  mint : x.base.readU64 (x.route.vector+8) = x.account 5
  dst : x.base.readU64 (x.route.vector+16) = x.account 4
  user : x.base.readU64 (x.route.vector+24) = x.account 2
end FarmAudit.Guard.Staking.Token
