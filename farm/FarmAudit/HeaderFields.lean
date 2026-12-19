import FarmAudit.EqualOwner

namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

theorem loaded_header (call : ExitCall LeanFarms.adapter pid c s p d)
    (loads : Loads c s) (agree : InputAgrees s e) :
    e.readU64 (entry s 0 + 80) = 152 ∧ e.readU64 (entry s 0 + 88) = 0x3130304d5241464c := by
  have valid : IsFarm LeanFarms.adapter pid c (farmOf LeanFarms.adapter c p) := call.pos.2.2.2.2
  have full : Full s 0 := call.full 0 (by decide)
  have key : keyAt s (entry s 0) = farmOf LeanFarms.adapter c p := call.farm
  have len := LeanFarms.ld_len loads full
  rw [key] at len
  have n : s.readU64 (entry s 0 + 80) = 152 := len.symm.trans valid.2.1
  have word := LeanFarms.ld_u64 loads full 0 (by rw [n]; decide)
  rw [key,UInt64.add_zero] at word
  have copy (off : UInt64) (small : off.toNat ≤ 88) :
      e.readU64 (entry s 0 + off) = s.readU64 (entry s 0 + off) := by
    apply Kit.readU64_congr
    intro k hk
    apply agree
    have bound := UInt64.lt_iff_toNat_lt.mp hk
    change k.toNat < 8 at bound
    rw [LeanFarms.entry_zero,UInt64.toNat_add,UInt64.toNat_add]
    change 0x400000000 ≤ ((0x400000008 + off.toNat) % (2^64) + k.toNat) % (2^64)
    omega
  exact ⟨(copy _ (by decide)).trans n,(copy _ (by decide)).trans (word.symm.trans valid.2.2)⟩

end FarmAudit
