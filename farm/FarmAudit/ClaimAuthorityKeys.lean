import FarmAudit.ClaimInputFrame
namespace FarmAudit.Guard.Pay.Invoke
open LeanSVM Spec Spec.Built FarmSafety Parser

private theorem key_far (machine : Machine s pid) (fi : Full s i) (fj : Full s j)
    (k : Nat) (hk : k < 32) (off : UInt64) (hlo : 160 ≤ off.toNat) (hhi : off.toNat ≤ 232) :
    Far (entry s i+8+UInt64.ofNat k) 1 (entry s j+off) 8 := by
  have rgi : InRegion (entry s i) := (machine.laid.2 i (Nat.le_of_lt fi.1)).1
  obtain ⟨_,mi⟩ := rgi
  have rgj : InRegion (entry s j) := (machine.laid.2 j (Nat.le_of_lt fj.1)).1
  obtain ⟨_,mj⟩ := rgj
  have gap : i = j ∨ (entry s i).toNat + 10336 ≤ (entry s j).toNat ∨
      (entry s j).toNat + 10336 ≤ (entry s i).toNat := by
    by_cases eq : i = j
    · exact Or.inl eq
    · by_cases lt : i < j
      · have := LeanFarms.entry_apart machine.laid lt (Nat.le_of_lt fj.1) fi
        exact Or.inr (Or.inl (by omega))
      · have := LeanFarms.entry_apart machine.laid (i := j) (j := i) (by omega) (Nat.le_of_lt fi.1) fj
        exact Or.inr (Or.inr (by omega))
  unfold Far
  simp only [UInt64.toNat_add,UInt64.toNat_ofNat',show (8 : UInt64).toNat = 8 by decide]
  rcases gap with eq | ha | hb
  · subst j; exact ⟨Or.inl (by omega),by omega,by omega⟩
  · exact ⟨Or.inl (by omega),by omega,by omega⟩
  · exact ⟨Or.inr (by omega),by omega,by omega⟩


theorem booked_key (hm : Machine s pid) (full : ∀ i < 8, Full s i) (ag : InputAgrees s e)
    (i : Nat) (hi : i<8) :
    Kit.bytesAt (booked s e slot lo high total).mem (entry s i+8) 32 = keyAt s (entry s i) := by
  apply LeanFarms.bytesAt_eq_iff.mpr
  intro k hk
  have sep (j : Nat) (hj : j<8) (off : UInt64) (lower : 160 ≤ off.toNat) (upper : off.toNat ≤ 232) :=
    key_far hm (full i hi) (full j hj) k hk off lower upper
  change (booked s e slot lo high total).readU8 (entry s i+8+UInt64.ofNat k) = _
  simp only [booked,r8_w64_far (sep 1 (by decide) 184 (by decide) (by decide)),r8_w64_far (sep 1 (by decide) 176 (by decide) (by decide)),r8_w64_far (sep 1 (by decide) 168 (by decide) (by decide)),r8_w64_far (sep 0 (by decide) 232 (by decide) (by decide)),r8_w64_far (sep 0 (by decide) 216 (by decide) (by decide)),r8_w64_far (sep 0 (by decide) 208 (by decide) (by decide)),r8_w64_far (sep 0 (by decide) 200 (by decide) (by decide))]
  apply ag
  have rg : InRegion (entry s i) := (hm.laid.2 _ (Nat.le_of_lt (full i hi).1)).1
  obtain ⟨ll,ul⟩ := rg
  simp only [UInt64.toNat_add,UInt64.toNat_ofNat',UInt64.reduceToNat]; omega

theorem invocation_pda (x : Tx) (hm : Machine x.initial pid) (v : Visit x after)
    (hh : x.cpiState.cpiHandler = x.initial.cpiHandler)
    (keys : ∀ i < 8, Kit.bytesAt x.cpiState.mem (x.account i+8) 32 = keyAt x.initial (x.account i))
    (unsigned : ¬ Signed x.initial (keyAt x.initial (x.account 6))) :
    Kit.createProgramAddress [Kit.tagBytes LeanFarms.tagAuth,keyAt x.initial (x.account 0),⟨#[x.bump]⟩] pid =
      some (keyAt x.initial (x.account 6)) := by
  have names : Kit.signerKeys x.cpiState.mem x.invocation =
      [Kit.bytesAt x.cpiState.mem (x.account 6+8) 32] := by
    unfold Kit.signerKeys; rw [decoded_metas]; rfl
  have signers : Kit.AgaveSigners x.cpiState.cpiHandler (Signed x.initial) pid := Eq.mpr (congrArg (fun h => Kit.AgaveSigners h (Signed x.initial) pid) hh) hm.signers
  have auth := keys 6 (by decide)
  rw [auth] at names
  have memKey : keyAt x.initial (x.account 6) ∈ Kit.signerKeys x.cpiState.mem x.invocation := by rw [names]; exact List.mem_cons_self ..
  have found := signers x.cpiState.mem x.invocation v.response _ memKey
  obtain ⟨group,mem,derived⟩ := found.resolve_left unsigned
  rw [decoded_seeds,keys 0 (by decide)] at mem
  obtain rfl := List.mem_singleton.mp mem
  exact derived

theorem authority_from_entry (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 2)
    (ok : (ofBuild lean_farms).run s after) (unsigned : ¬ Signed s (keyAt s (entry s 6))) :
    Kit.createProgramAddress [Kit.tagBytes LeanFarms.tagAuth,keyAt s (entry s 0),⟨#[s.readU8 (entry s 0+96)]⟩]
      pid = some (keyAt s (entry s 6)) := by
  obtain ⟨e,slot,lo,hi,total,amt,k,_,_,_,_,ag,hd,v⟩ := invocation_from_entry hm ld tag ok
  let x : Tx := ⟨s,booked s e slot lo hi total,amt,k⟩
  obtain ⟨full,_⟩ := classify_success s hm.laid ok
  apply invocation_pda x hm v (v.handler.trans hd) _ unsigned
  intro i bound
  have rg : InRegion (entry s i) := (hm.laid.2 _ (Nat.le_of_lt (full i bound).1)).1
  exact (input_key_bytes (staged_input x) rg 8 (by decide)).trans (booked_key hm full ag i bound)
end FarmAudit.Guard.Pay.Invoke
