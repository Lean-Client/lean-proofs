import FarmAudit.OpenFrameFields

namespace FarmAudit.Guard.Opening
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem open_step (hm : Machine s pid) (full : ∀ i < 8, Full s i) (ld : Loads c s)
    (st : Stores c s after c') (ck : CheckedOpen pid s c) (h : Funded s after) :
    OpenStep pid (Signed s) s.slot c c' (keyAt s (entry s 0)) (keyAt s (entry s 1))
      (keyAt s (entry s 2)) (keyAt s (entry s 3)) (keyAt s (entry s 7)) (keyAt s (entry s 5)) := by
  have done := settle hm full ld st ck h
  obtain ⟨_,_,_,_,_,e,f,r,v⟩ := h
  have ret := returned hm full ld ck v
  have frame := return_frame v ret
  have farm := open_frame_0 hm full ld st frame
  have src := open_frame_2 hm full ld st frame
  have dst := open_frame_3 hm full ld st frame
  have mints := Probe.token_mints hm full ld ck v
  have fresh : Signed s (keyAt s (entry s 0)) ∧ (chainAccount s c 0).owner = pid ∧
      (chainAccount s c 0).len = 152 ∧ (chainAccount s c 0).u64 0 = 0 := ck.1.2
  obtain ⟨bumpEq,stakeKey,rewardKey⟩ := stored_keys done.record
  obtain ⟨magic,_,_,_,_,_,_,_,_,_,rateW,startW,endW,_,lastW,accW,carryW,totalW,paidW⟩ := done.record
  let a := chainAccount s c' 0
  have budgetEq : adapter.funded a = budgetOf s (dataPtr s) := by
    change (a.u64 80).toNat * ((a.u64 96).toNat - (a.u64 88).toNat) = _
    rw [show a.u64 80 = _ from rateW,show a.u64 96 = _ from endW,show a.u64 88 = _ from startW]
    rfl
  have sep (i j : Nat) (hi : i < 8) (hj : j < 8) (ne : i ≠ j) :=
    key_ne hm (full i hi) (full j hj) ne
  refine ⟨fresh.2,?_,⟨ck.2.1.signer,hm.keysHeld _ ck.2.1.signer⟩,?_,ck.2.2.stake,ck.2.2.reward,
    ⟨ck.2.2.distinct,sep 0 2 (by decide) (by decide) (by decide),sep 0 3 (by decide) (by decide) (by decide),
     sep 0 7 (by decide) (by decide) (by decide),sep 7 2 (by decide) (by decide) (by decide)⟩,ck.2.1.size,
    ⟨⟨farm.1.trans fresh.2.1,farm.2.1.trans fresh.2.2.1,magic⟩,stakeKey,rewardKey⟩,?_,?_,
    lastW.trans startW.symm,⟨accW,carryW,totalW,paidW⟩,?_,?_,other_accounts hm full ld st v ret⟩
  · rintro ⟨i,hi,flag,key⟩
    have eq := hm.distinct i 5 hi (full 5 (by decide)) key
    subst i
    exact flag ck.2.1.authorityFlag
  · change Kit.createProgramAddress [Kit.tagBytes tagAuth,_,⟨#[(chainAccount s c' 0).u8 8]⟩] pid = _
    rw [bumpEq]
    exact done.pda
  · change s.slot.toNat ≤ (a.u64 88).toNat ∧ (a.u64 88).toNat < (a.u64 96).toNat
    rw [show a.u64 88 = _ from startW,show a.u64 96 = _ from endW]
    exact ⟨UInt64.le_iff_toNat_le.mp done.window.1,UInt64.lt_iff_toNat_lt.mp done.window.2⟩
  · change 0 < adapter.funded a ∧ adapter.funded a < 2^64
    rw [budgetEq]
    exact done.budget
  · change TokMove _ _ _ _ _ (adapter.funded a)
    rw [budgetEq]
    exact ⟨sep 2 3 (by decide) (by decide) (by decide),src,dst,fun _ => ⟨done.covered,done.debit⟩,
      fun _ => done.credit,fun x y => (mints 2 (Or.inl rfl) x).trans (mints 3 (Or.inr rfl) y).symm,
      fun _ => ck.2.1.owner⟩
  · intro hl
    unfold MintAllowed
    rw [show (c (keyAt s (entry s 3))).key 0 = keyAt s (entry s 4) from mints 3 (Or.inr rfl) hl]
    exact ck.2.1.mint

theorem open_step_from_entry (hm : Machine s pid) (ld : Loads c s) (st : Stores c s after c')
    (tag : s.mem (dataPtr s) = 0) (ok : (ofBuild lean_farms).run s after) :
    OpenStep pid (Signed s) s.slot c c' (keyAt s (entry s 0)) (keyAt s (entry s 1))
      (keyAt s (entry s 2)) (keyAt s (entry s 3)) (keyAt s (entry s 7)) (keyAt s (entry s 5)) := by
  obtain ⟨ck,h⟩ := open_funded_from_entry hm ld tag ok
  exact open_step hm (classify_success s hm.laid ok).1 ld st ck h

theorem p4_of_stake (hs : PreservesBody .stake) : P4 (ofBuild lean_farms) adapter := by
  apply p4_after_funding_transfer _ hs
  intro pid c c' s after inv hm _ ld st _ full _ _ ck h
  exact inv_open inv (open_step hm full ld st ck h)

end FarmAudit.Guard.Opening
