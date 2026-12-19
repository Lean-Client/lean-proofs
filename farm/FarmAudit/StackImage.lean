import FarmAudit.StakeConsumer
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

/-- Most recent store first. Only widths used between Exit and its CPI are represented. -/
inductive StackWrite where
  | byte (a : UInt64) (v : UInt8)
  | four (a : UInt64) (v : UInt32)
  | word (a v : UInt64)

def StackWrite.atAddr : StackWrite → UInt64
  | .byte a _ | .four a _ | .word a _ => a

def StackWrite.width : StackWrite → Nat
  | .byte .. => 1
  | .four .. => 4
  | .word .. => 8

def StackWrite.put (e : SvmState) : StackWrite → SvmState
  | .byte a v => e.writeU8 a v
  | .four a v => e.writeU32 a v
  | .word a v => e.writeU64 a v

def image (base : SvmState) : List StackWrite → SvmState
  | [] => base
  | w :: tail => w.put (image base tail)

private instance (a b : UInt64) (k n : Nat) : Decidable (Far a k b n) := by unfold Far; infer_instance

def lookupWord (base : SvmState) (a : UInt64) : List StackWrite → Option UInt64
  | [] => some (base.readU64 a)
  | w :: tail =>
    if Far a 8 w.atAddr w.width then lookupWord base a tail
    else match w with
    | .word b v => if a = b then some v else none
    | _ => none

theorem image_word (base : SvmState) (a : UInt64) (xs : List StackWrite) {v}
    (h : lookupWord base a xs = some v) : (image base xs).readU64 a = v := by
  induction xs with
  | nil => exact Option.some.inj h
  | cons w tail ih =>
    simp only [lookupWord] at h
    split at h
    next separated =>
      apply Eq.trans _ (ih h)
      cases w with
      | byte b t => exact r64_w8_far separated
      | four b t => exact r64_w32_far separated
      | word b t => exact r64_w64_far separated
    next =>
      cases w with
      | byte | four => contradiction
      | word b t =>
        simp only at h
        split at h
        next eq => cases eq; cases h; exact Kit.readU64_writeU64_same _ _ _
        next => contradiction

def lookupByte (base : SvmState) (a : UInt64) : List StackWrite → Option UInt8
  | [] => some (base.readU8 a)
  | w :: tail =>
    if Far a 1 w.atAddr w.width then lookupByte base a tail
    else match w with
    | .byte b v => if a = b then some v else none
    | .four b v => if a = b then some v.toUInt8
      else if a = b+1 then some (v >>> 8).toUInt8
      else if a = b+2 then some (v >>> 16).toUInt8
      else if a = b+3 then some (v >>> 24).toUInt8 else none
    | _ => none

theorem image_byte (base : SvmState) (a : UInt64) (xs : List StackWrite) {v}
    (h : lookupByte base a xs = some v) : (image base xs).readU8 a = v := by
  induction xs with
  | nil => exact Option.some.inj h
  | cons w tail ih =>
    simp only [lookupByte] at h
    split at h
    next separated =>
      apply Eq.trans _ (ih h)
      cases w with
      | byte b t => exact r8_w8_far separated
      | four b t => exact r8_w32_far separated
      | word b t => exact r8_w64_far separated
    next =>
      cases w with
      | word => contradiction
      | byte b t =>
        simp only at h
        split at h
        next eq => cases eq; cases h; simp [image,StackWrite.put,SvmState.readU8,SvmState.writeU8]
        next => contradiction
      | four b t =>
        obtain ⟨b0,b1,b2,b3⟩ := Kit.mem_writeU32_bytes (image base tail) b t
        simp only at h
        split at h
        next eq => cases eq; cases h; exact b0
        next =>
          split at h
          next eq => cases eq; cases h; exact b1
          next =>
            split at h
            next eq => cases eq; cases h; exact b2
            next =>
              split at h
              next eq => cases eq; cases h; exact b3
              next => contradiction

def lowWrites : List StackWrite → Bool
  | [] => true
  | w :: tail => decide (w.atAddr.toNat + w.width ≤ 0x400000000) && lowWrites tail

theorem image_agrees (e : SvmState) (xs : List StackWrite) (low : lowWrites xs = true) :
    InputAgrees e (image e xs) := by
  induction xs with
  | nil => exact fun _ _ => rfl
  | cons w tail ih =>
    simp only [lowWrites,Bool.and_eq_true,decide_eq_true_eq] at low
    intro x hx
    refine Eq.trans ?_ (ih low.2 x hx)
    have apart : Far x 1 w.atAddr w.width := by
      have limit := x.toNat_lt
      exact ⟨Or.inr (Nat.le_trans low.1 hx),by omega,Nat.le_trans low.1 (by decide)⟩
    cases w with
    | byte => exact r8_w8_far apart
    | four => exact r8_w32_far apart
    | word => exact r8_w64_far apart

end FarmAudit
