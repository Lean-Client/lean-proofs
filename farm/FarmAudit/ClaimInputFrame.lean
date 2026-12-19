import FarmAudit.ClaimFinalRecords
namespace FarmAudit.Guard.Pay.Invoke
open LeanSVM Spec Spec.Built FarmSafety Parser

def ledgerRanges (s : SvmState) : List (UInt64 × Nat) :=
  [(entry s 1+184,8),(entry s 1+176,8),(entry s 1+168,8),(entry s 0+232,8),(entry s 0+216,8),(entry s 0+208,8),(entry s 0+200,8)]

private theorem outside_word (a b : UInt64) (lim : b.toNat+8 < 2^64)
    (test : a.toNat < b.toNat ∨ b.toNat+8 ≤ a.toNat) : Kit.Outside a b := by
  unfold Kit.Outside
  rw [UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,UInt64.toNat_add]
  change a.toNat < b.toNat ∨ (b.toNat+8) % _ ≤ a.toNat
  rwa [Nat.mod_eq_of_lt lim]

theorem claim_frame (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 2)
    (ok : (ofBuild lean_farms).run s after) :
    LeanFarms.Frame s after 0x400000000 (ledgerRanges s ++ [(entry s 4+152,8),(entry s 3+152,8)]) := by
  obtain ⟨e,slot,lo,hi,total,amt,k,_,_,_,_,ag,_,effect⟩ := transfer_from_entry hm ld tag ok
  let x : Tx := ⟨s,booked s e slot lo hi total,amt,k⟩
  obtain ⟨full,_⟩ := classify_success s hm.laid ok
  have bound (i : Nat) (hi : i<8) (off : UInt64) (small : off.toNat ≤ 232) : (entry s i+off).toNat+8 < 2^64 := by
    have rg : InRegion (entry s i) := (hm.laid.2 _ (Nat.le_of_lt (full i hi).1)).1
    obtain ⟨_,up⟩ := rg
    rw [UInt64.toNat_add]; omega
  have first : LeanFarms.Frame s e 0x400000000 [] := fun a ha _ => ag a ha
  have bookedFrame : LeanFarms.Frame s x.base 0x400000000 (ledgerRanges s) := by
    unfold ledgerRanges
    exact (((((((first).write64 (entry s 0+200) slot (bound 0 (by decide) 200 (by decide))).write64 (entry s 0+208) lo (bound 0 (by decide) 208 (by decide))).write64 (entry s 0+216) hi (bound 0 (by decide) 216 (by decide))).write64 (entry s 0+232) total (bound 0 (by decide) 232 (by decide))).write64 (entry s 1+168) lo (bound 1 (by decide) 168 (by decide))).write64 (entry s 1+176) hi (bound 1 (by decide) 176 (by decide))).write64 (entry s 1+184) 0 (bound 1 (by decide) 184 (by decide))
  apply bookedFrame.trans
  intro a ha excluded
  have outside (j : Nat) (hj : j < 8) (mem : (entry s j+152,8) ∈ ([(entry s 4+152,8),(entry s 3+152,8)] : List (UInt64 × Nat))) :
      Kit.Outside a (entry s j+152) := by
    have test := excluded _ mem
    change a.toNat < (entry s j+152).toNat ∨ (entry s j+152).toNat+8 ≤ a.toNat at test
    have lim := bound j hj 152 (by decide)
    exact outside_word a _ lim test
  have ef : PaidTransfer x after := effect
  have left : after.mem a = x.cpiState.mem a :=
    ef.effect.frame a (outside 4 (by decide) (List.mem_cons_self ..))
      (outside 3 (by decide) (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have right : x.cpiState.mem a = x.base.mem a := staged_input x a ha
  exact left.trans right
end FarmAudit.Guard.Pay.Invoke
