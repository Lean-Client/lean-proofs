import FarmAudit.PayBooking
namespace FarmAudit.Guard.Pay
open LeanSVM Spec Spec.Built FarmSafety Parser

structure PacketInput where
  initial : SvmState
  base : SvmState
  amount : UInt64
abbrev PacketInput.account (x : PacketInput) := entry x.initial

def Payload (x : PacketInput) (after : SvmState) (beginAt : Mach) : Prop :=
  ∃ (r : Nat → UInt64) (fs : List Frame) (xs : List StackWrite),
    fs.map Frame.ret ∈ [[958,147],[1031,147],[1092,147],[1153,147]] ∧
    r 1 = x.account 4 ∧ r 8 = x.account 5 ∧ r 9 = x.account 3 ∧ r 6 = x.account 6 ∧
    (image x.base xs).readU64 0x200002ea0 = x.account 7 ∧
    (image x.base xs).readU8 0x200002ff0 = 12 ∧
    (image x.base xs).readU64 0x200002ff1 = x.amount ∧
    (image x.base xs).readU8 0x200002ff9 = x.initial.readU8 (x.account 5+132) ∧
    (∃ n, Run n beginAt ⟨r,442,fs,image x.base xs⟩) ∧
    Halts lean_farms.insns ⟨r,442,fs,image x.base xs⟩ (.exit 0 after)

theorem wire_booked (fr : InRegion (entry s 0)) (pr : InRegion (entry s 1))
    (wire : Wire s e) : Wire s (booked s e slot lo hi total) := by
  intro i
  have bound : i.addr.toNat + 8 ≤ 0x400000000 := by cases i <;> decide
  simpa (disch := first | assumption | decide) only [booked,stack_read_after_account] using wire i

theorem residual (trace : Run n m v) (h : Halts lean_farms.insns m o) : Halts lean_farms.insns v o := by
  induction trace with
  | zero => exact h
  | snoc _ edge ih => have prev := ih h; rw [halts_iff,edge] at prev; exact prev

end FarmAudit.Guard.Pay
