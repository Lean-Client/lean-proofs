import FarmAudit.OpenProbeVisit
namespace FarmAudit.Guard.Opening.Probe
open LeanSVM Spec Spec.Built FarmSafety Parser

def Protected (s : SvmState) (a : UInt64) : Prop :=
  0x400000000 ≤ a.toNat ∧ (a.toNat < 0x400000060 ∨ 0x4000000f8 ≤ a.toNat) ∧
    Kit.Outside a (entry s 2+152) ∧ Kit.Outside a (entry s 3+152)

private theorem gap (hm : Machine s pid) (full : ∀ i < 8, Full s i) (h : i < j) (hj : j < 8) :
    (entry s i).toNat + 10336 ≤ (entry s j).toNat := by
  have := LeanFarms.entry_apart hm.laid h (Nat.le_of_lt (full j hj).1) (full i (by omega))
  omega

theorem header_safe (hm : Machine s pid) (full : ∀ i < 8, Full s i)
    (i : Nat) (hi : i < 8) (o : UInt64) (small : o.toNat < 88) : Protected s (entry s i+o) := by
  have reg (j : Nat) (hj : j < 8) : InRegion (entry s j) := (hm.laid.2 _ (Nat.le_of_lt (full j hj).1)).1
  obtain ⟨lo,up⟩ := reg i hi
  have addr : (entry s i + o).toNat = (entry s i).toNat + o.toNat := by rw [UInt64.toNat_add]; omega
  have sep (j : Nat) (hj : j < 8) : Kit.Outside (entry s i+o) (entry s j+152) := by
    obtain ⟨_,uj⟩ := reg j hj
    unfold Kit.Outside
    simp only [UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,addr,UInt64.toNat_add,UInt64.reduceToNat]
    rcases Nat.lt_trichotomy i j with h|he|h
    · have := gap hm full h hj; exact Or.inl (by omega)
    · subst j; exact Or.inl (by omega)
    · have := gap hm full h hi; exact Or.inr (by omega)
  refine ⟨by omega,?_,sep 2 (by decide),sep 3 (by decide)⟩
  by_cases zero : i = 0
  · subst i; left; rw [addr]; change 0x400000008 + o.toNat < _; omega
  · have apart := gap hm full (i := 0) (j := i) (by omega) hi
    rw [LeanFarms.entry_zero] at apart; change 0x400000008+10336 ≤ _ at apart; exact Or.inr (by omega)

theorem later_safe (hm : Machine s pid) (full : ∀ i < 8, Full s i)
    (ha : (entry s 4).toNat ≤ a.toNat) : Protected s a := by
  have g := gap hm full (i := 0) (j := 4) (by decide) (by decide)
  rw [LeanFarms.entry_zero] at g; change 0x400000008+10336 ≤ _ at g
  have sep (j : Nat) (hj : j < 4) : Kit.Outside a (entry s j+152) := by
    have diff := gap hm full hj (by decide)
    right
    simp only [UInt64.le_iff_toNat_le,UInt64.toNat_add,UInt64.reduceToNat]
    omega
  exact ⟨by omega,Or.inr (by omega),sep 2 (by decide),sep 3 (by decide)⟩

set_option maxRecDepth 4096 in
theorem protected_base (v : FundedAt s e after f r) (a : UInt64) (ha : Protected s a) :
    (packet s e).base.mem a = s.mem a := by
  let first := Funding.packet s e
  obtain ⟨lo,outside,src,dst⟩ := ha
  exact (v.paid.effect.frame a src dst).trans ((image_agrees first.base (Funding.writesInvokeFrame first) rfl a lo).trans
    ((record_frame (withClock s e) (recordWrites s) rfl a outside).trans (clock_inputs v.agreement a lo)))

theorem protected_cpi (v : FundedAt s e after f r) (a : UInt64) (ha : Protected s a) :
    (packet s e).cpiState.mem a = s.mem a :=
  (image_agrees _ (writesInvokeFrame (packet s e)) rfl a ha.1).trans (protected_base v a ha)

theorem base_len (hm : Machine s pid) (full : ∀ i < 8, Full s i) (v : FundedAt s e after f r)
    (i : Nat) (hi : i < 8) : (packet s e).base.readU64 (entry s i+80) = s.readU64 (entry s i+80) := by
  apply Kit.readU64_congr
  intro k hk
  rw [UInt64.add_assoc]
  apply protected_base v _ (header_safe hm full i hi _ ?_)
  have ks := UInt64.lt_iff_toNat_lt.mp hk
  change k.toNat < 8 at ks
  rw [UInt64.toNat_add]; change (80+_)%_ < 88; omega

theorem packet_key (hm : Machine s pid) (full : ∀ i < 8, Full s i) (v : FundedAt s e after f r)
    (i : Nat) (hi : i < 8) : Kit.bytesAt (packet s e).cpiState.mem (entry s i+8) 32 = keyAt s (entry s i) := by
  apply LeanFarms.bytesAt_eq_iff.mpr
  intro j hj
  rw [UInt64.add_assoc]
  apply protected_cpi v _ (header_safe hm full i hi _ ?_)
  simp only [UInt64.toNat_add,UInt64.toNat_ofNat',UInt64.reduceToNat]; omega

end FarmAudit.Guard.Opening.Probe
