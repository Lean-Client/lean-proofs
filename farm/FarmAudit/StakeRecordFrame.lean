import FarmAudit.StakeTokenEffect
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser

def admitted : WordLoc → Bool
  | .frame a => decide (a.toNat+8 ≤ 0x400000000)
  | .acct i o => decide ((i.val = 0 ∧ (o = 200 ∨ o = 208 ∨ o = 216 ∨ o = 224)) ∨
      (i.val = 1 ∧ 88 ≤ o.toNat ∧ o.toNat+8 ≤ 192))

theorem record_outside (s e : SvmState) (ws : List RecordWrite)
    (bounds : ws.all (fun w => admitted w.1) = true)
    (safe : ∀ l, admitted l = true → Far a 1 (l.addr s) 8) : (recordImage s e ws).mem a = e.mem a := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨l,v⟩ := w
    simp only [List.all_cons,Bool.and_eq_true] at bounds
    exact (r8_w64_far (safe l bounds.1)).trans (ih bounds.2)

theorem transfer_bounds (k : Route) : (transferWrites k s last lo hi total amt due).all (fun w => admitted w.1) = true := by
  cases k <;> rfl

def recordRanges (s : SvmState) : List (UInt64 × Nat) :=
  [(entry s 0+224,8),(entry s 0+216,8),(entry s 0+208,8),(entry s 0+200,8),(entry s 1+88,104)]

private theorem bound_addr (hm : Machine s pid) (fi : Full s i) (o : UInt64) (h : o.toNat ≤ 224) :
    (entry s i+o).toNat = (entry s i).toNat+o.toNat ∧ (entry s i+o).toNat+8 ≤ 2^64 := by
  have rg : InRegion (entry s i) := (hm.laid.2 _ (Nat.le_of_lt fi.1)).1
  obtain ⟨_,cap⟩ := rg
  rw [UInt64.toNat_add]; omega

theorem transfer_frame (hm : Machine s pid) (full : ∀ i < 8, Full s i) (ag : InputAgrees s e) (k : Route) :
    LeanFarms.Frame s (recordImage s e (transferWrites k s last lo hi total amt due)) 0x400000000 (recordRanges s) := by
  intro a lo out
  apply Eq.trans (record_outside s e _ (transfer_bounds k) ?_) (ag a lo)
  have cap := a.toNat_lt
  intro l valid
  cases l with
  | frame q =>
    have h : q.toNat+8 ≤ 0x400000000 := of_decide_eq_true valid
    change 0x400000000 ≤ a.toNat at lo
    change Far a 1 q 8
    unfold Far; omega
  | acct i o =>
    simp only [admitted,decide_eq_true_eq] at valid
    change Far a 1 (entry s i.val+o) 8
    rcases valid with ⟨i0,off⟩ | ⟨i1,lower,upper⟩
    · rw [i0]; rcases off with rfl | rfl | rfl | rfl
      · have h := out (entry s 0+200,8) (by simp [recordRanges])
        change a.toNat < (entry s 0+200).toNat ∨ (entry s 0+200).toNat+8 ≤ a.toNat at h
        exact ⟨h.imp (fun q => Nat.succ_le_of_lt q) id,by omega,(bound_addr hm (full 0 (by decide)) 200 (by decide)).2⟩
      · have h := out (entry s 0+208,8) (by simp [recordRanges])
        change a.toNat < (entry s 0+208).toNat ∨ (entry s 0+208).toNat+8 ≤ a.toNat at h
        exact ⟨h.imp (fun q => Nat.succ_le_of_lt q) id,by omega,(bound_addr hm (full 0 (by decide)) 208 (by decide)).2⟩
      · have h := out (entry s 0+216,8) (by simp [recordRanges])
        change a.toNat < (entry s 0+216).toNat ∨ (entry s 0+216).toNat+8 ≤ a.toNat at h
        exact ⟨h.imp (fun q => Nat.succ_le_of_lt q) id,by omega,(bound_addr hm (full 0 (by decide)) 216 (by decide)).2⟩
      · have h := out (entry s 0+224,8) (by simp [recordRanges])
        change a.toNat < (entry s 0+224).toNat ∨ (entry s 0+224).toNat+8 ≤ a.toNat at h
        exact ⟨h.imp (fun q => Nat.succ_le_of_lt q) id,by omega,(bound_addr hm (full 0 (by decide)) 224 (by decide)).2⟩
    · rw [i1]
      have b := bound_addr hm (full 1 (by decide)) o (by omega)
      have start := bound_addr hm (full 1 (by decide)) 88 (by decide)
      have h := out (entry s 1+88,104) (by simp [recordRanges])
      change a.toNat < (entry s 1+88).toNat ∨ (entry s 1+88).toNat+104 ≤ a.toNat at h
      unfold Far; change (entry s 1+88).toNat = (entry s 1).toNat+88 ∧ _ at start
      omega

theorem transfer_suffix (hm : Machine s pid) (full : ∀ i < 8, Full s i) (ag : InputAgrees s e) (k : Route) :
    SuffixAgrees s (recordImage s e (transferWrites k s last lo hi total amt due)) := by
  intro a ha
  have rg : InRegion (entry s 2) := (hm.laid.2 _ (Nat.le_of_lt (full 2 (by decide)).1)).1
  apply transfer_frame hm full ag k a (Nat.le_trans rg.1 ha)
  have dis (i : Nat) (h : i < 2) (o : UInt64) (n : Nat) (sm : o.toNat ≤ 224) (sz : n ≤ 104) :
      (entry s i+o).toNat+n ≤ a.toNat := by
    have gap := LeanFarms.entry_apart hm.laid h (Nat.le_of_lt (full 2 (by decide)).1) (full i (by omega))
    have b := bound_addr hm (full i (by omega)) o sm
    omega
  intro w member
  simp only [recordRanges,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (dis 0 (by decide) 224 8 (by decide) (by decide))
  · exact Or.inr (dis 0 (by decide) 216 8 (by decide) (by decide))
  · exact Or.inr (dis 0 (by decide) 208 8 (by decide) (by decide))
  · exact Or.inr (dis 0 (by decide) 200 8 (by decide) (by decide))
  · exact Or.inr (dis 1 (by decide) 88 104 (by decide) (by decide))
end FarmAudit.Guard.Staking
