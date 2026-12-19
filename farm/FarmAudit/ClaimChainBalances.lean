import FarmAudit.ClaimTokenEffect
namespace FarmAudit.Guard.Pay.Invoke
open LeanSVM Spec Spec.Built FarmSafety Parser

def TransferFromEntry (s after : SvmState) : Prop :=
  ∃ (e : SvmState) (slot lo hi total amt : UInt64) (k : Route),
    let x : Tx := ⟨s,booked s e slot lo hi total,amt,k⟩
    amt.toNat = owed s ∧ total.toNat = (paid s).toNat + owed s ∧ slot.toNat = bookedSlot s ∧
    limbValue lo hi = sourceAccumulator s ∧ InputAgrees s e ∧ Visit x after ∧ PaidTransfer x after

theorem transfer_from_entry (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 2)
    (ok : (ofBuild lean_farms).run s after) : TransferFromEntry s after := by
  obtain ⟨e,slot,lo,hi,total,amt,k,due,pd,ts,acc,ag,hh,v⟩ := invocation_from_entry hm ld tag ok
  let x : Tx := ⟨s,booked s e slot lo hi total,amt,k⟩
  obtain ⟨full,_⟩ := classify_success s hm.laid ok
  obtain ⟨_,_,_,_,_,program,ext⟩ := signed_position_from_entry hm ld (Or.inl tag) ok
  have suffix : SuffixAgrees s x.base := booked_suffix hm full ag
  have h : x.cpiState.cpiHandler = s.cpiHandler := v.handler.trans hh
  exact ⟨e,slot,lo,hi,total,amt,k,due,pd,ts,acc,ag,v,paid_transfer x hm ld full suffix h v program ext⟩

private theorem read_balance (t : SvmState) (a : UInt64) (A : Account) (v : A.Same (view t a))
    (size : 165 ≤ A.len.toNat) : (t.readU64 (a+152)).toNat = tokenAmount A := by
  have q : (t.readU64 (a+88+64)).toNat = tokenAmount A := raw_balance v size
  rwa [UInt64.add_assoc] at q

theorem chain_balances (x : Tx) (hm : Machine x.initial pid) (ld : Loads c x.initial)
    (st : Stores c x.initial after c') (full : ∀ i < 8, Full x.initial i)
    (sf : SuffixAgrees x.initial x.base) (p : PaidTransfer x after) :
    x.amount.toNat ≤ tokenAmount (chainAccount x.initial c 4) ∧
    tokenAmount (chainAccount x.initial c' 4) + x.amount.toNat = tokenAmount (chainAccount x.initial c 4) ∧
    tokenAmount (chainAccount x.initial c' 3) = tokenAmount (chainAccount x.initial c 3) + x.amount.toNat := by
  have region : Region x := ⟨fun i hi => (hm.laid.2 _ (Nat.le_of_lt (full i hi).1)).1⟩
  have su := staged_suffix x region sf
  have bal (i : Nat) (hi : i < 8) (low : 2 ≤ i) (size : 165 ≤ x.base.readU64 (x.account i+80)) :
      (x.cpiState.readU64 (x.account i+152)).toNat = tokenAmount (chainAccount x.initial c i) ∧
      tokenAmount (chainAccount x.initial c' i) = (after.readU64 (x.account i+152)).toNat := by
    have initialLen := suffix_len sf hm (full i hi) low
    have chainLen := LeanFarms.ld_len ld (full i hi)
    have frameLen := frame_word p.effect
      (small_fields_far hm (full i hi) (full 4 (by decide)) 80 152 (by decide) (by decide) (Or.inr (Or.inl (by decide))))
      (small_fields_far hm (full i hi) (full 3 (by decide)) 80 152 (by decide) (by decide) (Or.inr (Or.inl (by decide))))
    have big : 165 ≤ (chainAccount x.initial c i).len.toNat := by
      rw [chainLen,← initialLen]; exact UInt64.le_iff_toNat_le.mp size
    have pre := read_balance x.cpiState (x.account i) (chainAccount x.initial c i)
      (@suffix_view x.initial x.cpiState pid c i su hm ld (full i hi) low) big
    have post := LeanFarms.st_u64 st (full i hi) 64 (by
      rw [frameLen,suffix_len su hm (full i hi) low,← initialLen]
      exact Nat.le_trans (by decide) (UInt64.le_iff_toNat_le.mp size))
    rw [UInt64.add_assoc] at post
    exact ⟨pre,congrArg UInt64.toNat post⟩
  obtain ⟨v0,v1⟩ := bal 4 (by decide) (by decide) p.vaultSize
  obtain ⟨d0,d1⟩ := bal 3 (by decide) (by decide) p.destSize
  have cover := p.covered
  have debit := p.effect.debit
  have credit := p.effect.credit
  rw [← v0,← d0,d1,v1,debit,credit]
  exact ⟨cover,Nat.sub_add_cancel cover,rfl⟩

theorem balances_from_entry (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 2)
    (ok : (ofBuild lean_farms).run s after) (st : Stores c s after c') :
    let reward := owedTo LeanFarms.adapter c s.slot (keyAt s (entry s 1))
    reward ≤ tokenAmount (chainAccount s c 4) ∧
    tokenAmount (chainAccount s c' 4) + reward = tokenAmount (chainAccount s c 4) ∧
    tokenAmount (chainAccount s c' 3) = tokenAmount (chainAccount s c 3) + reward := by
  obtain ⟨full,_⟩ := classify_success s hm.laid ok
  obtain ⟨f,_,_⟩ := claim_reward_vault hm ld tag ok
  obtain ⟨p,pf,_⟩ := signed_position_from_entry hm ld (Or.inl tag) ok
  have reward : owedTo LeanFarms.adapter c s.slot (keyAt s (entry s 1)) = owed s := by
    unfold owedTo; rw [pf]
    apply LeanFarms.owed_eq ld (full 0 (by decide)) (full 1 (by decide))
    · rw [← LeanFarms.ld_len ld (full 0 (by decide)),f.2.1]; rfl
    · rw [← LeanFarms.ld_len ld (full 1 (by decide)),p.2.1]; rfl
  obtain ⟨e,slot,lo,hi,total,amt,k,due,_,_,_,ag,_,effect⟩ := transfer_from_entry hm ld tag ok
  let x : Tx := ⟨s,booked s e slot lo hi total,amt,k⟩
  have res := chain_balances x hm ld st full (booked_suffix hm full ag) effect
  dsimp only
  rw [reward,← due]; exact res
end FarmAudit.Guard.Pay.Invoke
