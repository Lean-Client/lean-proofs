import FarmAudit.PosEntry
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

private theorem region_add (rg : InRegion p) (a : UInt64) (small : a.toNat ≤ 256) :
    0x400000000 ≤ (p+a).toNat := by
  obtain ⟨lo,hi⟩ := rg
  rw [UInt64.toNat_add]; omega

/-- Input words within the serialized header and the first 160 data bytes. -/
theorem record_word (h : InputAgrees s e) (rg : InRegion p) (off : UInt64) (small : off.toNat ≤ 248) :
    e.readU64 (p+off) = s.readU64 (p+off) := by
  apply Kit.readU64_congr
  intro k hk
  apply h
  rw [UInt64.add_assoc]
  apply region_add rg
  have bound := UInt64.lt_iff_toNat_lt.mp hk
  change k.toNat < 8 at bound
  rw [UInt64.toNat_add]; omega

theorem loaded_position (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) (agree : InputAgrees s e) :
    LeanFarms.PosOk e (entry s 1) (entry s 0) (entry s 2) (dataPtr s + dataLen s) := by
  have full : Full s 1 := call.full 1 (by decide)
  have rg (i : Nat) (h : i < 8) : InRegion (entry s i) := (machine.laid.2 i (Nat.le_of_lt (call.full i h).1)).1
  have pos : keyAt s (entry s 1) = p := call.pos.1
  have len := LeanFarms.ld_len loads full
  rw [pos] at len
  have size : s.readU64 (entry s 1 + 80) = 104 := len.symm.trans call.pos.2.2.1
  have bytes (base : UInt64) (inside : InRegion base) (off : UInt64) (n : off.toNat ≤ 128) :
      Kit.bytesAt e.mem (base+off) 32 = Kit.bytesAt s.mem (base+off) 32 := by
    apply LeanFarms.bytesAt_eq_iff.mpr
    intro j hj
    apply agree
    rw [UInt64.add_assoc]
    apply region_add inside
    rw [UInt64.toNat_add,UInt64.toNat_ofNat']; omega
  have own := (LeanFarms.ld_owner loads full).symm
  rw [pos,call.pos.2.1] at own
  have program : Kit.bytesAt s.mem (dataPtr s + dataLen s) 32 = pid := machine.program
  have rgEnd : InRegion (entry s (count s)) := (machine.laid.2 _ (Nat.le_refl _)).1
  have endPtr : dataPtr s + dataLen s = entry s (count s) + 9 := by
    rw [(call_wire call).1]; unfold dataPtr; rw [UInt64.add_assoc]; rfl
  have signKey : Kit.key e (entry s 1 + 40) = Kit.key e (dataPtr s + dataLen s) := by
    apply LeanFarms.key_eq_iff.mpr
    rw [bytes _ (rg 1 (by decide)) 40 (by decide),endPtr,bytes _ rgEnd 9 (by decide),←endPtr]
    exact own.trans program.symm
  have writable : s.readU8 (entry s 1 + 2) ≠ 0 := call.writable.2.1
  have signer : s.readU8 (entry s 2 + 1) ≠ 0 := call.owner.2
  have flag (base : UInt64) (inside : InRegion base) (off : UInt64) (n : off.toNat ≤ 256) :
      e.readU8 (base+off) = s.readU8 (base+off) := agree _ (region_add inside _ n)
  refine ⟨⟨(flag _ (rg 1 (by decide)) 2 (by decide)) ▸ writable,signKey,
    (record_word agree (rg 1 (by decide)) 80 (by decide)).trans size⟩,?_,?_,?_,
    (flag _ (rg 2 (by decide)) 1 (by decide)) ▸ signer⟩
  · have word := LeanFarms.ld_u64 loads full 0 (by rw [size]; decide)
    rw [pos,UInt64.add_zero] at word
    exact (record_word agree (rg 1 (by decide)) 88 (by decide)).trans (word.symm.trans call.pos.2.2.2.1)
  · have field := LeanFarms.ld_key loads full 8 (by rw [size]; decide)
    rw [pos,UInt64.add_assoc] at field
    apply LeanFarms.key_eq_iff.mpr
    rw [bytes _ (rg 0 (by decide)) 8 (by decide),bytes _ (rg 1 (by decide)) 96 (by decide)]
    exact call.farm.trans field
  · have field := LeanFarms.ld_key loads full 40 (by rw [size]; decide)
    rw [pos,UInt64.add_assoc] at field
    apply LeanFarms.key_eq_iff.mpr
    rw [bytes _ (rg 2 (by decide)) 8 (by decide),bytes _ (rg 1 (by decide)) 128 (by decide)]
    exact call.owner.1.trans field
end FarmAudit
