import FarmAudit.OpenBudgetContract
namespace FarmAudit.Guard.Opening
open LeanSVM Spec Spec.Built FarmSafety Parser

abbrev keyWord (s : SvmState) (i : Nat) (off : UInt64) := s.readU64 (entry s i + off)

/-- Contains all nineteen words of the 152-byte record in the first full account. -/
def inFarmRecord (w : StackWrite) : Bool :=
  decide (0x400000060 ≤ w.atAddr.toNat ∧ w.atAddr.toNat + w.width ≤ 0x4000000f8)

theorem record_frame (e : SvmState) (ws : List StackWrite) (inside : ws.all inFarmRecord = true)
    (a : UInt64) (outside : a.toNat < 0x400000060 ∨ 0x4000000f8 ≤ a.toNat) :
    (image e ws).mem a = e.mem a := by
  induction ws with
  | nil => rfl
  | cons w tail ih =>
    simp only [List.all_cons,Bool.and_eq_true] at inside
    obtain ⟨lo,hi⟩ := of_decide_eq_true inside.1
    have lim := a.toNat_lt
    have sep : Far a 1 w.atAddr w.width := ⟨by omega,by omega,by omega⟩
    refine Eq.trans ?_ (ih inside.2)
    cases w with
    | word => exact r8_w64_far sep
    | byte => exact r8_w8_far sep
    | four => exact r8_w32_far sep

theorem clock_inputs (ag : InputAgrees s e) : InputAgrees s (withClock s e) := by
  intro a ha
  exact ((image_agrees _ (clockWrites _) rfl) a ha).trans (((image_agrees _ (scheduleWrites s) rfl) a ha).trans (ag a ha))

theorem vault_read (hm : Machine s pid) (full : ∀ i < 8, Full s i) (ag : InputAgrees s e)
    (i : Nat) (pos : 0 < i) (hi : i < 8) (off : UInt64) (small : off.toNat ≤ 32)
    (ws : List StackWrite) (inside : ws.all inFarmRecord = true) :
    (image (withClock s e) ws).readU64 (entry s i + off) = keyWord s i off := by
  have gap := LeanFarms.entry_apart hm.laid pos (Nat.le_of_lt (full i hi).1) (full 0 (by decide))
  rw [LeanFarms.entry_zero] at gap
  have region := (hm.laid.2 i (Nat.le_of_lt (full i hi).1)).1
  refine Eq.trans ?_ (input_word (clock_inputs ag) region off (by omega))
  apply Kit.readU64_congr
  intro k hk
  apply record_frame _ _ inside
  right
  have ks := UInt64.lt_iff_toNat_lt.mp hk
  change k.toNat < 8 at ks
  change 0x400000008 + _ + 10336 ≤ _ at gap
  obtain ⟨_,up⟩ := region
  change (entry s i).toNat + 2^24 < 2^64 at up
  simp only [UInt64.toNat_add]
  omega

end FarmAudit.Guard.Opening
