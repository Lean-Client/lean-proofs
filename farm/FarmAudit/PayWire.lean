import FarmAudit.RewardContract
namespace FarmAudit.Guard.Pay
open LeanSVM Spec Spec.Built FarmSafety Parser

inductive Arg | vault | mint | dest | auth | token | decimals | bump

def Arg.addr : Arg → UInt64
  | .vault => 0x200001ec8 | .mint => 0x200001eb8 | .dest => 0x200001ee8 | .auth => 0x200001ee0
  | .token => 0x200001ed8 | .decimals => 0x200001ed0 | .bump => 0x200001ef0

def Arg.value (s : SvmState) : Arg → UInt64
  | .vault => entry s 4 | .mint => entry s 5 | .dest => entry s 3 | .auth => entry s 6 | .token => entry s 7
  | .decimals => (s.readU8 (entry s 5+132)).toUInt64 | .bump => (s.readU8 (entry s 0+96)).toUInt64

def Wire (s e : SvmState) := ∀ i : Arg, e.readU64 i.addr = i.value s
abbrev paid (s : SvmState) := s.readU64 (entry s 0+232)
abbrev owed (s : SvmState) := LeanFarms.dueAt s (entry s 0) (entry s 1) s.slot.toNat
theorem Wire.write (w : Wire s e) (sep : ∀ i : Arg, Far i.addr 8 a 8) : Wire s (e.writeU64 a v) :=
  fun i => (r64_w64_far (sep i)).trans (w i)

def lowAt (ret : Nat) (f : Frame) (e : SvmState) : UInt64 :=
  if ret = 903 then e.readU64 0x200001e88 else if ret = 976 then e.readU64 0x200001e90 else f.r9
def highAt (ret : Nat) (e : SvmState) : UInt64 :=
  if ret = 903 then e.readU64 0x200001ea8 else if ret = 976 then e.readU64 0x200001e88 else e.readU64 0x200001eb0
def lastAt (ret : Nat) (e : SvmState) :=
  if ret = 1100 then e.readU64 0x200001ec0 else e.readU64 0x200001ea0
def bookedSlot (s : SvmState) := max (farmLast s).toNat (effectiveSlot s).toNat

structure Caller (s : SvmState) (ret : Nat) (lo hi : UInt64) (f : Frame) (e : SvmState) : Prop where
  sp : f.r10 = 0x200002000
  farm : f.r6 = entry s 0
  pos : f.r7 = entry s 1
  prior : f.r8 = paid s
  wire : Wire s e
  loEq : lowAt ret f e = lo
  hiEq : highAt ret e = hi
  last : (lastAt ret e).toNat = bookedSlot s

end FarmAudit.Guard.Pay
