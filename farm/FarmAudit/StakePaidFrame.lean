import FarmAudit.StakePaidContract
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

theorem paid_frame (x : Ledger) (hm : Machine x.initial pid) (full : ∀ i < 8, Full x.initial i)
    (p : Paid pid c after x) : LeanFarms.Frame x.initial after 0x400000000
      (recordRanges x.initial ++ [(x.tx.account 3+152,8),(x.tx.account 4+152,8)]) := by
  have before : LeanFarms.Frame x.initial x.tx.base 0x400000000 (recordRanges x.initial) :=
    transfer_frame hm full p.inputs x.route
  apply before.trans
  intro a ha ex
  have tok (b : UInt64) (mem : (b,8) ∈ ([(x.tx.account 3+152,8),(x.tx.account 4+152,8)] : List (UInt64 × Nat))) :
      Kit.Outside a b := by
    rcases ex _ mem with h|h
    · exact Or.inl (UInt64.lt_iff_toNat_lt.mpr h)
    · right; apply UInt64.le_iff_toNat_le.mpr
      rw [UInt64.toNat_add]; exact Nat.le_trans (Nat.mod_le ..) h
  exact (p.effect.effect.frame a (tok _ (List.mem_cons_self ..)) (tok _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).trans
    (image_agrees x.tx.base (Token.writesInvokeFrame x.tx) rfl a ha)

theorem paid_word (x : Ledger) (hm : Machine x.initial pid) (full : ∀ i < 8, Full x.initial i)
    (p : Paid pid c after x) (i : Fin 8) (hi : i.val < 2) (off : UInt64) (bound : off.toNat ≤ 224)
    (lookup : recordLookup x.initial x.base (.acct i off) x.writes = some v) :
    after.readU64 (entry x.initial i.val+off) = v := by
  have sep (j : Nat) (hj : j < 8) (ne : i.val ≠ j) :=
    small_fields_far hm (full i.val i.isLt) (full j hj) off 152 bound (by decide) (Or.inl ne)
  exact (frame_word p.effect.effect (sep 3 (by decide) (by omega)) (sep 4 (by decide) (by omega))).trans
    ((record_word (image_agrees x.tx.base (Token.writesInvokeFrame x.tx) rfl)
      (hm.laid.2 _ (Nat.le_of_lt (full i.val i.isLt).1)).1 off (by omega)).trans (read_record hm full (.acct i off) x.writes lookup))

end FarmAudit.Guard.Staking
