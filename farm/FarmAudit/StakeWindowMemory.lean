import FarmAudit.StakeRuntimeOrigin
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser

abbrev stakeDecimals (s : SvmState) := (s.readU8 (entry s 5+132)).toUInt64

def prepWrites (s : SvmState) (fresh : Bool) : List StackWrite :=
  [.word 0x200001f58 (stakeDecimals s),.word 0x200001f60 (farmTotal s),.word 0x200001f70 (flagWord fresh)]

def clockWrites (e : SvmState) : List StackWrite :=
  [.word 0x200001ff0 e.unixTimestamp,.word 0x200001fe8 e.leaderScheduleEpoch,.word 0x200001fe0 e.epoch,
   .word 0x200001fd8 e.epochStartTimestamp,.word 0x200001fd0 e.slot]

def savedWrites (s : SvmState) : List StackWrite :=
  [.word 0x200001f38 (farmTotal s),.word 0x200001f40 (s.readU64 (entry s 0+216)),
   .word 0x200001f48 (s.readU64 (entry s 0+208)),.word 0x200001f50 (farmLast s)]

abbrev withPrep (s e : SvmState) (fresh : Bool) := image e (prepWrites s fresh)
abbrev withClock (s e : SvmState) (fresh : Bool) := image (withPrep s e fresh) (clockWrites e)
abbrev withFields (s e : SvmState) (fresh : Bool) := image (withClock s e fresh) (savedWrites s)
abbrev withWindow (s e : SvmState) (fresh : Bool) :=
  (withFields s e fresh).writeU64 0x200001f30 (effectiveSlot s)

theorem stack_inputs (ag : InputAgrees s e) (ws : List StackWrite) (lo : lowWrites ws = true) :
    InputAgrees s (image e ws) := fun a ha => (image_agrees e ws lo a ha).trans (ag a ha)

theorem input_farm (ag : InputAgrees s e) (off : UInt64) (bound : off.toNat ≤ 240) :
    e.readU64 (entry s 0+off) = s.readU64 (entry s 0+off) := by
  apply Kit.readU64_congr
  intro j hj
  apply ag
  have small := UInt64.lt_iff_toNat_lt.mp hj
  change j.toNat < 8 at small
  rw [LeanFarms.entry_zero,UInt64.toNat_add,UInt64.toNat_add]
  change 0x400000000 ≤ ((0x400000008+off.toNat)%(2^64)+j.toNat)%(2^64)
  omega

structure WindowRegs (s : SvmState) (r : Nat → UInt64) : Prop where
  farm : r 6 = entry s 0
  position : r 7 = entry s 1
  user : r 8 = entry s 2
  amount : r 9 = s.readU64 (dataPtr s+1)
  stack : r 10 = 0x200002000

end FarmAudit.Guard.Staking
