import FarmAudit.ClaimChainBalances
namespace FarmAudit.Guard.Pay.Invoke
open LeanSVM Spec Spec.Built FarmSafety Parser

theorem record_separation (hm : Machine s pid) (fi : Full s i) (fj : Full s j)
    (u v : UInt64) (su : u.toNat ≤ 232) (sv : v.toNat ≤ 232)
    (sep : i ≠ j ∨ u.toNat+8 ≤ v.toNat ∨ v.toNat+8 ≤ u.toNat) :
    Far (entry s i+u) 8 (entry s j+v) 8 := by
  have ri : InRegion (entry s i) := (hm.laid.2 i (Nat.le_of_lt fi.1)).1
  obtain ⟨_,hi⟩ := ri
  have rj : InRegion (entry s j) := (hm.laid.2 j (Nat.le_of_lt fj.1)).1
  obtain ⟨_,hj⟩ := rj
  unfold Far; simp only [UInt64.toNat_add]
  by_cases eq : i = j
  · subst j; omega
  · rcases Nat.lt_or_gt_of_ne eq with lt | lt
    · have := LeanFarms.entry_apart hm.laid lt (Nat.le_of_lt fj.1) fi; omega
    · have := LeanFarms.entry_apart hm.laid lt (Nat.le_of_lt fi.1) fj; omega

def Records (s t : SvmState) (slot lo hi total : UInt64) : Prop :=
  t.readU64 (entry s 0+200) = slot ∧
  t.readU64 (entry s 0+208) = lo ∧
  t.readU64 (entry s 0+216) = hi ∧
  t.readU64 (entry s 0+232) = total ∧
  t.readU64 (entry s 1+168) = lo ∧
  t.readU64 (entry s 1+176) = hi ∧
  t.readU64 (entry s 1+184) = 0

theorem records_booked (hm : Machine s pid) (full : ∀ i < 8, Full s i) :
    Records s (booked s e slot lo hi total) slot lo hi total := by
  unfold Records booked
  have apart (i j : Nat) (hi : i<8) (hj : j<8) (u v : UInt64) (hu : u.toNat ≤ 232) (hv : v.toNat ≤ 232)
      (sep : i ≠ j ∨ u.toNat+8 ≤ v.toNat ∨ v.toNat+8 ≤ u.toNat) :=
    record_separation hm (full i hi) (full j hj) u v hu hv sep
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [r64_w64_far (apart 0 1 (by decide) (by decide) 200 184 (by decide) (by decide) (by decide)),
        r64_w64_far (apart 0 1 (by decide) (by decide) 200 176 (by decide) (by decide) (by decide)),
        r64_w64_far (apart 0 1 (by decide) (by decide) 200 168 (by decide) (by decide) (by decide)),
        r64_w64_far (apart 0 0 (by decide) (by decide) 200 232 (by decide) (by decide) (by decide)),
        r64_w64_far (apart 0 0 (by decide) (by decide) 200 216 (by decide) (by decide) (by decide)),
        r64_w64_far (apart 0 0 (by decide) (by decide) 200 208 (by decide) (by decide) (by decide))]
    exact Kit.readU64_writeU64_same ..
  · rw [r64_w64_far (apart 0 1 (by decide) (by decide) 208 184 (by decide) (by decide) (by decide)),
        r64_w64_far (apart 0 1 (by decide) (by decide) 208 176 (by decide) (by decide) (by decide)),
        r64_w64_far (apart 0 1 (by decide) (by decide) 208 168 (by decide) (by decide) (by decide)),
        r64_w64_far (apart 0 0 (by decide) (by decide) 208 232 (by decide) (by decide) (by decide)),
        r64_w64_far (apart 0 0 (by decide) (by decide) 208 216 (by decide) (by decide) (by decide))]
    exact Kit.readU64_writeU64_same ..
  · rw [r64_w64_far (apart 0 1 (by decide) (by decide) 216 184 (by decide) (by decide) (by decide)),
        r64_w64_far (apart 0 1 (by decide) (by decide) 216 176 (by decide) (by decide) (by decide)),
        r64_w64_far (apart 0 1 (by decide) (by decide) 216 168 (by decide) (by decide) (by decide)),
        r64_w64_far (apart 0 0 (by decide) (by decide) 216 232 (by decide) (by decide) (by decide))]
    exact Kit.readU64_writeU64_same ..
  · rw [r64_w64_far (apart 0 1 (by decide) (by decide) 232 184 (by decide) (by decide) (by decide)),
        r64_w64_far (apart 0 1 (by decide) (by decide) 232 176 (by decide) (by decide) (by decide)),
        r64_w64_far (apart 0 1 (by decide) (by decide) 232 168 (by decide) (by decide) (by decide))]
    exact Kit.readU64_writeU64_same ..
  · rw [r64_w64_far (apart 1 1 (by decide) (by decide) 168 184 (by decide) (by decide) (by decide)),
        r64_w64_far (apart 1 1 (by decide) (by decide) 168 176 (by decide) (by decide) (by decide))]
    exact Kit.readU64_writeU64_same ..
  · rw [r64_w64_far (apart 1 1 (by decide) (by decide) 176 184 (by decide) (by decide) (by decide))]
    exact Kit.readU64_writeU64_same ..
  · exact Kit.readU64_writeU64_same ..

theorem final_word (x : Tx) (hm : Machine x.initial pid) (full : ∀ i < 8, Full x.initial i)
    (p : PaidTransfer x after) (i : Nat) (hi : i<2) (off : UInt64) (bound : off.toNat ≤ 232) :
    after.readU64 (x.account i+off) = x.base.readU64 (x.account i+off) := by
  have fi := full i (by omega)
  exact (frame_word p.effect (record_separation hm fi (full 4 (by decide)) off 152 bound (by decide) (Or.inl (by omega)))
    (record_separation hm fi (full 3 (by decide)) off 152 bound (by decide) (Or.inl (by omega)))).trans
    (account_word (staged_input x) (hm.laid.2 _ (Nat.le_of_lt fi.1)).1 off bound)

theorem records_from_entry (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 2)
    (ok : (ofBuild lean_farms).run s after) :
    ∃ slot lo hi total, Records s after slot lo hi total ∧ slot.toNat = bookedSlot s ∧
      limbValue lo hi = sourceAccumulator s ∧ total.toNat = (paid s).toNat + owed s := by
  obtain ⟨e,slot,lo,hi,total,amt,k,due,pd,ts,acc,_,_,effect⟩ := transfer_from_entry hm ld tag ok
  obtain ⟨full,_⟩ := classify_success s hm.laid ok
  let x : Tx := ⟨s,booked s e slot lo hi total,amt,k⟩
  have wr := final_word x hm full effect
  have orig := records_booked (e := e) (slot := slot) (lo := lo) (hi := hi) (total := total) hm full
  refine ⟨slot,lo,hi,total,?_,ts,acc,pd⟩
  change Records x.initial after slot lo hi total
  unfold Records
  rw [wr 0 (by decide) 200 (by decide),wr 0 (by decide) 208 (by decide),wr 0 (by decide) 216 (by decide),wr 0 (by decide) 232 (by decide),wr 1 (by decide) 168 (by decide),wr 1 (by decide) 176 (by decide),wr 1 (by decide) 184 (by decide)]
  exact orig
end FarmAudit.Guard.Pay.Invoke
