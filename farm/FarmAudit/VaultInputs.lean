import FarmAudit.ResumeExit
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

theorem input_key_bytes (agree : InputAgrees s e) (rg : InRegion base)
    (off : UInt64) (small : off.toNat ≤ 104) :
    Kit.bytesAt e.mem (base+off) 32 = Kit.bytesAt s.mem (base+off) 32 := by
  apply LeanFarms.bytesAt_eq_iff.mpr
  intro j hj
  apply agree
  obtain ⟨lo,hi⟩ := rg
  rw [UInt64.toNat_add,UInt64.toNat_add,UInt64.toNat_ofNat']
  omega

theorem vault_keys (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) (agree : InputAgrees s e) :
    Kit.key e (entry s 4 + 8) = Kit.key e (entry s 0 + 104) := by
  have f0 : Full s 0 := call.full 0 (by decide)
  have f4 : Full s 4 := call.full 4 (by decide)
  have idFarm : keyAt s (entry s 0) = farmOf LeanFarms.adapter c p := call.farm
  have len : s.readU64 (entry s 0 + 80) = 152 := (loaded_header call loads (e := s) (fun _ _ => rfl)).1
  have field := LeanFarms.ld_key loads f0 16 (by rw [len]; decide)
  rw [idFarm,UInt64.add_assoc] at field
  have selected : Kit.bytesAt s.mem (entry s 4 + 8) 32 =
      (c (farmOf LeanFarms.adapter c p)).key 16 := call.vault
  apply LeanFarms.key_eq_iff.mpr
  rw [input_key_bytes (base := entry s 4) agree (machine.laid.2 4 (Nat.le_of_lt f4.1)).1 8 (by decide),
      input_key_bytes (base := entry s 0) agree (machine.laid.2 0 (Nat.zero_le _)).1 104 (by decide)]
  exact selected.trans field

theorem destination_length (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) (agree : InputAgrees s e) :
    165 ≤ e.readU64 (entry s 3 + 80) := by
  have full : Full s 3 := call.full 3 (by decide)
  have src := LeanFarms.ld_len loads full
  have dest : keyAt s (entry s 3) = d := call.dest
  rw [dest] at src
  rw [input_word (p := entry s 3) agree (machine.laid.2 3 (Nat.le_of_lt full.1)).1 80 (by decide),← src]
  rcases call.destToken.2.1 with short | extended
  · rw [short]; decide
  · rw [extended.2.1]; decide

end FarmAudit
