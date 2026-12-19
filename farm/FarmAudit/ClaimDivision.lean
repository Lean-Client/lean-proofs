import FarmAudit.CheckedAccrualContract
import Spec.MulDiv
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser
private theorem compiled_loop : DivLoopAt lean_farms.insns 591 := by
  simp [DivLoopAt]
private theorem compiled_slow : SlowAt lean_farms.insns 614 591 := by
  simp [SlowAt]

abbrev remWord (s : SvmState) := emissionWord s % farmTotal s
abbrev fractionNat (s : SvmState) := (remWord s).toNat * (2^64-1) / (farmTotal s).toNat

/-- The fractional contribution fits in a word since its first factor is a remainder. -/
theorem fraction_fits (nz : farmTotal s ≠ 0) : fractionNat s < 2^64 := by
  have pos : 0 < (farmTotal s).toNat := Nat.pos_of_ne_zero (fun z => nz (UInt64.toNat_inj.mp z))
  have less : (remWord s).toNat < (farmTotal s).toNat := by
    rw [remWord,UInt64.toNat_mod]; exact Nat.mod_lt _ pos
  apply (Nat.div_lt_iff_lt_mul pos).2
  calc (remWord s).toNat * (2^64-1) ≤ (remWord s).toNat * (2^64) := Nat.mul_le_mul_left _ (by decide)
       _ < (farmTotal s).toNat * (2^64) := Nat.mul_lt_mul_of_pos_right less (by decide)
       _ = _ := Nat.mul_comm ..

private theorem source_fraction (s e : SvmState) (nz : farmTotal s ≠ 0) :
    ∃ z : UInt64, z.toNat = fractionNat s ∧
      Kit.MD.mulDiv128Slow (remWord s) 0xffffffffffffffff (farmTotal s) 0x200002ff8 e =
        .ok () (e.writeU64 0x200002ff8 z) := by
  cases eq : Kit.MD.mulDiv128Slow (remWord s) 0xffffffffffffffff (farmTotal s) 0x200002ff8 e with
  | ok u t =>
    obtain ⟨z,rfl,quot⟩ := Kit.MD.mulDiv128Slow_ok _ _ _ _ _ _ _ nz eq
    exact ⟨z,quot,rfl⟩
  | err code t =>
    have bound := (Kit.MD.mulDiv128Slow_err _ _ _ _ _ _ _ nz eq).1
    exact False.elim (Nat.not_le_of_lt (fraction_fits nz) bound)
theorem slow_fraction (r : Nat → UInt64) (hd : fs.length + 2 < 64)
    (a : r 1 = remWord s) (b : r 2 = 0xffffffffffffffff) (c : r 3 = farmTotal s)
    (out : r 4 = 0x200002ff8) (nz : farmTotal s ≠ 0)
    (h : Halts lean_farms.insns ⟨r,614,f::fs,e⟩ o) :
    ∃ z : UInt64, z.toNat = fractionNat s ∧
      Returns lean_farms.insns f fs 0 (e.writeU64 0x200002ff8 z) o := by
  obtain ⟨z,hz,eq⟩ := source_fraction s e nz
  have run : Kit.MD.mulDiv128Slow (r 1) (r 2) (r 3) (r 4) e = .ok () (e.writeU64 0x200002ff8 z) := by
    rw [a,b,c,out]; exact eq
  have result := slow_call compiled_slow compiled_loop hd h
  rw [run] at result
  exact ⟨z,hz,result⟩

end FarmAudit.Guard
