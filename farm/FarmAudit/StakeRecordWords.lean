import FarmAudit.StakeFarmCommit
namespace FarmAudit.Guard.Staking
open LeanSVM Spec FarmSafety Parser

inductive WordLoc where
  | frame (a : UInt64)
  | acct (i : Fin 8) (off : UInt64)
  deriving DecidableEq

def WordLoc.addr (s : SvmState) : WordLoc → UInt64
  | .frame a => a
  | .acct i off => entry s i.val + off

def WordLoc.apart : WordLoc → WordLoc → Bool
  | .frame a, .frame b => decide ((a.toNat+8 ≤ b.toNat ∨ b.toNat+8 ≤ a.toNat) ∧ a.toNat+8 ≤ 2^64 ∧ b.toNat+8 ≤ 2^64)
  | .frame a, .acct _ u | .acct _ u, .frame a => decide (a.toNat+8 ≤ 0x400000000 ∧ u.toNat ≤ 224)
  | .acct i u, .acct j v => decide (u.toNat ≤ 224 ∧ v.toNat ≤ 224 ∧ (i.val ≠ j.val ∨ u.toNat+8 ≤ v.toNat ∨ v.toNat+8 ≤ u.toNat))

theorem WordLoc.separate (hm : Machine s pid) (full : ∀ i < 8, Full s i) (a b : WordLoc) (ok : a.apart b = true) :
    Far (a.addr s) 8 (b.addr s) 8 := by
  have gap (i : Fin 8) (u q : UInt64) (h : q.toNat+8 ≤ 0x400000000 ∧ u.toNat ≤ 224) :
      Far q 8 (entry s i.val+u) 8 := by
    have region : InRegion (entry s i.val) := (hm.laid.2 i.val (Nat.le_of_lt (full _ i.isLt).1)).1
    obtain ⟨lo,hi⟩ := region
    unfold Far; rw [UInt64.toNat_add]; omega
  cases a <;> cases b <;> simp only [apart,decide_eq_true_eq] at ok
  · exact ok
  · exact gap _ _ _ ok
  · rename_i i u q
    have h := gap i u q ok
    exact ⟨Or.symm h.1,h.2.2,h.2.1⟩
  · exact small_fields_far hm (full _ (Fin.isLt _)) (full _ (Fin.isLt _)) _ _ ok.1 ok.2.1 ok.2.2

abbrev RecordWrite := WordLoc × UInt64

def recordImage (s e : SvmState) : List RecordWrite → SvmState
  | [] => e
  | (a,v)::ws => (recordImage s e ws).writeU64 (a.addr s) v

def recordLookup (s e : SvmState) (a : WordLoc) : List RecordWrite → Option UInt64
  | [] => some (e.readU64 (a.addr s))
  | (b,v)::ws => if a = b then some v else if a.apart b then recordLookup s e a ws else none

theorem read_record (hm : Machine s pid) (full : ∀ i < 8, Full s i) (a : WordLoc) (ws : List RecordWrite)
    (ok : recordLookup s e a ws = some v) : (recordImage s e ws).readU64 (a.addr s) = v := by
  induction ws with
  | nil => exact Option.some.inj ok
  | cons head ws ih =>
    obtain ⟨b,u⟩ := head
    by_cases same : a = b
    · subst b; simp [recordLookup] at ok
      exact (Kit.readU64_writeU64_same ..).trans ok
    · by_cases apart : a.apart b = true
      · simp [recordLookup,same,apart] at ok
        exact (r64_w64_far (a.separate hm full b apart)).trans (ih ok)
      · simp [recordLookup,same,apart] at ok

end FarmAudit.Guard.Staking
