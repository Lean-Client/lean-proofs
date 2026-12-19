import FarmAudit.PacketEffects
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

theorem small_fields_far (machine : Machine s pid) (fi : Full s i) (fj : Full s j)
    (u v : UInt64) (su : u.toNat ≤ 224) (sv : v.toNat ≤ 224)
    (sep : i ≠ j ∨ u.toNat+8 ≤ v.toNat ∨ v.toNat+8 ≤ u.toNat) :
    Far (entry s i+u) 8 (entry s j+v) 8 := by
  have ri : InRegion (entry s i) := (machine.laid.2 i (Nat.le_of_lt fi.1)).1
  have rj : InRegion (entry s j) := (machine.laid.2 j (Nat.le_of_lt fj.1)).1
  obtain ⟨_,hi⟩ := ri
  obtain ⟨_,hj⟩ := rj
  unfold Far; simp only [UInt64.toNat_add]
  by_cases eq : i = j
  · subst j; omega
  · rcases Nat.lt_or_gt_of_ne eq with lt | lt
    · have := LeanFarms.entry_apart machine.laid lt (Nat.le_of_lt fj.1) fi; omega
    · have := LeanFarms.entry_apart machine.laid lt (Nat.le_of_lt fi.1) fj; omega

theorem frame_word (effect : TransferEffect t t' src dst amt) (hs : Far a 8 src 8) (hd : Far a 8 dst 8) :
    t'.readU64 a = t.readU64 a := by
  apply Kit.readU64_congr
  intro k hk
  have small := UInt64.lt_iff_toNat_lt.mp hk
  change k.toNat < 8 at small
  have outside (b : UInt64) (h : Far a 8 b 8) : Kit.Outside (a+k) b := by
    obtain ⟨h,_,_⟩ := h
    unfold Kit.Outside
    simp only [UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,UInt64.toNat_add,UInt64.reduceToNat]
    omega
  exact effect.frame _ (outside _ hs) (outside _ hd)

theorem staged_word (x : ExitPacket) (saved : SavedPacket x) (i : Nat) (hi : i < 8)
    (off : UInt64) (small : off.toNat ≤ 224) : x.cpiState.readU64 (x.account i+off) = x.base.readU64 (x.account i+off) := by
  apply Kit.readU64_congr
  intro k hk
  apply image_agrees x.base (writesInvokeFrame x) rfl
  have bound := UInt64.lt_iff_toNat_lt.mp hk
  change k.toNat < 8 at bound
  obtain ⟨lo,up⟩ := saved.region i hi
  simp only [UInt64.toNat_add]; omega

theorem stored_headers (machine : Machine s pid) (call : ExitCall LeanFarms.adapter pid c s p d)
    (done : StakeWritten s m) (i : Nat) (hi : i < 8) :
    m.env.readU64 (entry s i+80) = s.readU64 (entry s i+80) := by
  obtain ⟨t,agree,_,_,_,eff⟩ := done.saved
  have full := call.full i hi
  rw [eff,r64_w64_far (small_fields_far machine full (call.full 1 (by decide)) 80 160 (by decide) (by decide) (Or.inr (Or.inl (by decide)))),
    r64_w64_far (small_fields_far machine full (call.full 0 (by decide)) 80 224 (by decide) (by decide) (Or.inr (Or.inl (by decide))))]
  exact input_word agree (machine.laid.2 i (Nat.le_of_lt full.1)).1 80 (by decide)
end FarmAudit
