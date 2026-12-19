import FarmAudit.ClaimInvokeContract
import FarmAudit.ExitPrincipal
namespace FarmAudit.Guard.Pay.Invoke
open LeanSVM Spec Spec.Built FarmSafety Parser

theorem staged_input (x : Tx) : InputAgrees x.base x.cpiState :=
  image_agrees x.base (writesInvokeFrame x) (by rcases x with ⟨s,e,a,k⟩; cases k <;> rfl)

theorem booked_suffix (hm : Machine s pid) (full : ∀ i < 8, Full s i)
    (ag : InputAgrees s e) : SuffixAgrees s (booked s e slot lo hi total) := by
  have region (i : Nat) (h : i < 8) := (hm.laid.2 i (Nat.le_of_lt (full i h).1)).1
  intro a ha
  have apart (i : Nat) (h : i < 2) (off : UInt64) (small : off.toNat ≤ 232) : Far a 1 (entry s i + off) 8 := by
    have gap := LeanFarms.entry_apart hm.laid (i := i) (j := 2) h (Nat.le_of_lt (full 2 (by decide)).1) (full i (by omega))
    obtain ⟨_,up⟩ := region i (by omega)
    have lim := a.toNat_lt
    unfold Far
    rw [UInt64.toNat_add]
    exact ⟨Or.inr (by omega),by omega,by omega⟩
  change (booked s e slot lo hi total).readU8 a = _
  simp only [booked,r8_w64_far (apart 1 (by decide) 184 (by decide)),r8_w64_far (apart 1 (by decide) 176 (by decide)),
    r8_w64_far (apart 1 (by decide) 168 (by decide)),r8_w64_far (apart 0 (by decide) 232 (by decide)),
    r8_w64_far (apart 0 (by decide) 216 (by decide)),r8_w64_far (apart 0 (by decide) 208 (by decide)),
    r8_w64_far (apart 0 (by decide) 200 (by decide))]
  exact ag _ (Nat.le_trans (region 2 (by decide)).1 ha)

theorem staged_suffix (x : Tx) (rg : Region x) (sf : SuffixAgrees x.initial x.base) :
    SuffixAgrees x.initial x.cpiState := fun a ha =>
  (staged_input x a (Nat.le_trans (rg.region 2 (by decide)).1 ha)).trans (sf a ha)

theorem suffix_key (hm : Machine s pid) (full : Full s i) (hi : 2 ≤ i) (sf : SuffixAgrees s t) :
    Kit.bytesAt t.mem (entry s i+8) 32 = keyAt s (entry s i) := by
  apply LeanFarms.bytesAt_eq_iff.mpr
  intro j hj
  rw [UInt64.add_assoc]
  apply suffix_at sf hm full hi
  rw [UInt64.toNat_add,UInt64.toNat_ofNat']; change (8 + _ % _) % _ ≤ _; omega

theorem suffix_word (hm : Machine s pid) (full : Full s i) (hi : 2 ≤ i) (sf : SuffixAgrees s t)
    (off : UInt64) (small : off.toNat ≤ 232) : t.readU64 (entry s i+off) = s.readU64 (entry s i+off) := by
  apply Kit.readU64_congr
  intro k hk
  rw [UInt64.add_assoc]
  apply suffix_at sf hm full hi
  have hk' := UInt64.lt_iff_toNat_lt.mp hk
  change k.toNat < 8 at hk'
  rw [UInt64.toNat_add]; omega

theorem account_word (ag : InputAgrees s t) (rg : InRegion a) (off : UInt64) (small : off.toNat ≤ 232) :
    t.readU64 (a+off) = s.readU64 (a+off) := by
  apply Kit.readU64_congr
  intro k hk
  apply ag
  have hk' := UInt64.lt_iff_toNat_lt.mp hk
  change k.toNat < 8 at hk'
  obtain ⟨l,u⟩ := rg
  simp only [UInt64.toNat_add]; omega

end FarmAudit.Guard.Pay.Invoke
