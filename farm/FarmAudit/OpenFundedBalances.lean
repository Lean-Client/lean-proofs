import FarmAudit.OpenFundedContract
namespace FarmAudit.Guard.Opening
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

/-- The token handler writes both balances relative to the original serialized accounts. -/
theorem initial_balances (hm : Machine s pid) (full : ∀ i < 8, Full s i)
    (v : FundedAt s e after f u) :
    let t := (Funding.packet s e).afterCpi
    let amount := (product s).toNat
    (t.readU64 (entry s 2+152)).toNat = (s.readU64 (entry s 2+152)).toNat - amount ∧
    amount ≤ (s.readU64 (entry s 2+152)).toNat ∧
    (t.readU64 (entry s 3+152)).toNat = (s.readU64 (entry s 3+152)).toNat + amount := by
  let x := Funding.packet s e
  have sf := Funding.initial_suffix hm full v.agreement
  have staged := image_agrees x.base (Funding.writesInvokeFrame x) rfl
  have s2 : InRegion (entry s 2) := (hm.laid.2 _ (Nat.le_of_lt (full 2 (by decide)).1)).1
  have su : SuffixAgrees s x.cpiState := fun a ha => (staged a (Nat.le_trans s2.1 ha)).trans (sf a ha)
  have src := Pay.Invoke.suffix_word hm (full 2 (by decide)) (by decide) su 152 (by decide)
  have dst := Pay.Invoke.suffix_word hm (full 3 (by decide)) (by decide) su 152 (by decide)
  refine ⟨v.paid.effect.debit.trans (congrArg (fun n : UInt64 => n.toNat - (product s).toNat) src),
    src ▸ v.paid.covered,v.paid.effect.credit.trans (congrArg (fun n : UInt64 => n.toNat + (product s).toNat) dst)⟩

theorem funded_balances_from_entry (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 0)
    (ok : (ofBuild lean_farms).run s after) :
    ∃ t r f, Finishes ⟨r,1909,[f],t⟩ after ∧
      budgetOf s (dataPtr s) ≤ (s.readU64 (entry s 2+152)).toNat ∧
      (t.readU64 (entry s 2+152)).toNat = (s.readU64 (entry s 2+152)).toNat - budgetOf s (dataPtr s) ∧
      (t.readU64 (entry s 3+152)).toNat = (s.readU64 (entry s 3+152)).toNat + budgetOf s (dataPtr s) := by
  obtain ⟨_,_,_,_,_,amount,e,f,r,v⟩ := open_funded_from_entry hm ld tag ok
  obtain ⟨src,covered,dst⟩ := initial_balances hm (classify_success s hm.laid ok).1 v
  rw [amount] at src covered dst
  exact ⟨_,r,f,v.continued,covered,src,dst⟩

end FarmAudit.Guard.Opening
