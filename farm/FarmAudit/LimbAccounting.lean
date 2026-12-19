import FarmAudit.ClaimCarry
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

abbrev endWord (s : SvmState) := s.readU64 (entry s 0+184)
def sourceAccumulator (s : SvmState) := (accrued s (entry s 0) s.slot.toNat).2.1
def limbValue (lo hi : UInt64) := hi.toNat * accS + lo.toNat

theorem effective_nat (s : SvmState) : (effectiveSlot s).toNat = min s.slot.toNat (endWord s).toNat := by
  by_cases lt : s.slot < endWord s
  · rw [effectiveSlot,ite_eq_left lt,Nat.min_eq_left (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp lt))]
  · have le := Nat.le_of_not_lt (fun h => lt (UInt64.lt_iff_toNat_lt.mpr h))
    rw [effectiveSlot,ite_eq_right lt,Nat.min_eq_right le]

private theorem source_form (s : SvmState) : sourceAccumulator s =
    (if (effectiveSlot s).toNat ≤ (farmLast s).toNat ∨ (farmTotal s).toNat = 0 then limbValue (oldLo s) (oldHi s)
     else limbValue (oldLo s) (oldHi s) +
       (farmRate s).toNat * ((effectiveSlot s).toNat - (farmLast s).toNat) * accS / (farmTotal s).toNat) := by
  unfold sourceAccumulator accrued accrueSpec
  rw [← effective_nat s]
  by_cases stale : (effectiveSlot s).toNat ≤ (farmLast s).toNat <;> by_cases empty : (farmTotal s).toNat = 0 <;>
    simp only [stale,empty,ite_false,ite_true,or_true,or_false,Nat.zero_add] <;> rfl

theorem active_value (active : ¬ effectiveSlot s ≤ farmLast s) (nz : farmTotal s ≠ 0)
    (ex : (emissionWord s).toNat = (farmRate s).toNat * ((effectiveSlot s).toNat - (farmLast s).toNat)) :
    sourceAccumulator s = limbValue (oldLo s) (oldHi s) + (whole s).toNat * accS + fractionNat s := by
  have nt := fun h => active (UInt64.le_iff_toNat_le.mpr h)
  have nn : (farmTotal s).toNat ≠ 0 := fun h => nz (UInt64.toNat_inj.mp h)
  rw [source_form,ite_eq_right (not_or_intro nt nn),← ex,mul_div_split _ _ (Nat.pos_of_ne_zero nn)]
  unfold whole fractionNat remWord
  rw [UInt64.toNat_div,UInt64.toNat_mod,accS_eq,Nat.add_assoc]

theorem carry_value (hz : z.toNat = fractionNat s) (sum : (highWord s).toNat = (oldHi s).toNat + (whole s).toNat)
    (inc : (highWord s + 1).toNat = (highWord s).toNat + 1) (take : room s ≤ z) :
    limbValue (z - room s) (highWord s + 1) = limbValue (oldLo s) (oldHi s) + (whole s).toNat * accS + fractionNat s := by
  have bound := (oldLo s).toNat_lt
  have le : oldLo s ≤ 0xffffffffffffffff := UInt64.le_iff_toNat_le.mpr (by change _ ≤ 18446744073709551615; omega)
  have rr := UInt64.toNat_sub_of_le _ _ le
  have cost := UInt64.le_iff_toNat_le.mp take
  unfold limbValue
  rw [inc,sum,UInt64.toNat_sub_of_le _ _ take,Nat.add_mul,Nat.add_mul,accS_eq]
  change (room s).toNat = 18446744073709551615 - (oldLo s).toNat at rr
  omega

theorem simple_value (hz : z.toNat = fractionNat s) (sum : (highWord s).toNat = (oldHi s).toNat + (whole s).toNat)
    (skip : ¬ room s ≤ z) :
    limbValue (oldLo s + z) (highWord s) = limbValue (oldLo s) (oldHi s) + (whole s).toNat * accS + fractionNat s := by
  have bound := (oldLo s).toNat_lt
  have le : oldLo s ≤ 0xffffffffffffffff := UInt64.le_iff_toNat_le.mpr (by change _ ≤ 18446744073709551615; omega)
  have rr := UInt64.toNat_sub_of_le _ _ le
  have cost := Nat.lt_of_not_ge (fun h => skip (UInt64.le_iff_toNat_le.mpr h))
  change (room s).toNat = 18446744073709551615 - (oldLo s).toNat at rr
  unfold limbValue
  rw [sum,UInt64.toNat_add,Nat.mod_eq_of_lt (by omega),Nat.add_mul]
  omega

theorem inactive_value (inactive : effectiveSlot s ≤ farmLast s ∨ farmTotal s = 0) :
    sourceAccumulator s = limbValue (oldLo s) (oldHi s) := by
  have hz : (effectiveSlot s).toNat ≤ (farmLast s).toNat ∨ (farmTotal s).toNat = 0 := inactive.imp UInt64.le_iff_toNat_le.mp (congrArg UInt64.toNat)
  rw [source_form,ite_eq_left hz]
end FarmAudit.Guard
