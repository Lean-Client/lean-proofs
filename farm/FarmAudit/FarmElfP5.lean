import FarmAudit.FarmElfSteps
namespace FarmAudit
open LeanSVM Kit Spec.Built FarmSafety LeanFarms

theorem elf_p5 : P5 (ofBuild lean_farms) adapter := by
  intro pid
  refine ⟨fun c hr f slot ps hf hn hps => ?_, fun c c' sg slot hr hs => ?_⟩
  · have I := (elf_reach hr).farm f hf
    have hL : ∀ p ∈ ps, PosOf pid c f p := fun p hp => ⟨(isPos_iff.mp (hps p hp).1).1, (hps p hp).2⟩
    have e : (ps.map (owedTo adapter c slot)).sum = (ps.map fun p => adapter.owed (c f) (c p) slot).sum :=
      sum_map_congr fun p hp => by
        show adapter.owed (c ((c p).key 8)) (c p) slot = _
        rw [(hL p hp).2]
    rw [e]
    exact owed_sum_le I slot hn hL
  · have hi := elf_reach hr
    have hstep := elf_step hs
    refine ⟨fun f0 hn0 hf0 => ?_, fun f0 hf0 => ?_, fun v hv hlt => ?_⟩
    · -- only an Open makes a farm
      have old : ∀ {f p t v : Key}, Touch pid c c' f p t v → FarmAcc pid (c' f) → FarmAcc pid (c f) → False :=
        @fun f _ _ _ T h1 h2 => by
          by_cases e : f0 = f
          · exact hn0 (e ▸ h2)
          · exact hn0 ((T.farmAcc f0 e).mp hf0)
      cases hstep with
      | @openFarm f u t v sv A h =>
        obtain ⟨T, hv, -⟩ := open_touch h
        by_cases e : f0 = f
        · rw [e]
          have z : adapter.paid (c' f) = 0 := by show ((c' f).u64 144).toNat = 0; rw [h.zero'.2.2.2]; rfl
          have rv : rewardVault adapter c' f = v := h.farm'.2.2
          rw [rv]
          exact ⟨z, (T.held v hv).1, h.move.gave (le72 hv.1.le)⟩
        · exact absurd ((T.farmAcc f0 e).mp hf0) hn0
      | @stake f p u t v amt h => exact (old (stake_touch hi h).1 ((farmAcc_iff h.farm').mpr h.farm) h.farm).elim
      | @claim f p u t v A h => exact (old (claim_touch hi h).1 ((farmAcc_iff h.farm').mpr h.farm) h.farm).elim
      | @exit f p u t v A h => exact (old (exit_touch hi h).1 ((farmAcc_iff h.farm').mpr h.farm) h.farm).elim
    · -- `paid` never goes down
      show aPaid (c f0) ≤ aPaid (c' f0)
      have same : ∀ {f p t v : Key}, Touch pid c c' f p t v → f0 ≠ f → aPaid (c f0) ≤ aPaid (c' f0) :=
        fun T hne => Nat.le_of_eq (T.farmEq f0 hf0 hne).paid.symm
      cases hstep with
      | @openFarm f u t v sv A h =>
        exact same (open_touch h).1 (fun e => farmMagic_ne ((e ▸ hf0).2.2.symm.trans h.wasNew.2.2))
      | @stake f p u t v amt h =>
        by_cases e : f0 = f
        · rw [e]; unfold aPaid; rw [h.farm'.f64 (h.farm'.2.1.trans h.farm.2.1) 144]; exact Nat.le_refl _
        · exact same (stake_touch hi h).1 e
      | @claim f p u t v A h =>
        by_cases e : f0 = f
        · rw [e]; have : aPaid (c' f) = aPaid (c f) + adapter.owed (c f) (c p) slot := h.paid'; omega
        · exact same (claim_touch hi h).1 e
      | @exit f p u t v A h =>
        by_cases e : f0 = f
        · rw [e]; unfold aPaid; rw [h.farm'.f64 (h.farm'.2.1.trans h.farm.2.1) 144]; exact Nat.le_refl _
        · exact same (exit_touch hi h).1 e
    · rcases held_decrease hi hstep hv hlt with ⟨f, p, u, t, A, h⟩ | ⟨f, p, u, t, A, h⟩
      · obtain ⟨hle, bal'⟩ := h.move.took (le72 hv.1.le)
        have z : ((c' p).u64 72).toNat = 0 := by rw [h.amount']; rfl
        refine ⟨p, isPos_iff.mpr ⟨h.pos, by rw [h.posFarm]; exact h.farm⟩, Or.inl ⟨?_, ?_⟩⟩
        · show (c ((c p).key 8)).key 16 = v
          rw [h.posFarm]; exact h.vault.symm
        · show ((c p).u64 72).toNat = ((c' p).u64 72).toNat + _
          rw [z, bal']; omega
      · obtain ⟨hle, bal'⟩ := h.move.took (le72 hv.1.le)
        refine ⟨p, isPos_iff.mpr ⟨h.pos, by rw [h.posFarm]; exact h.farm⟩, Or.inr ⟨?_, ?_⟩⟩
        · show (c ((c p).key 8)).key 48 = v
          rw [h.posFarm]; exact h.vault.symm
        · show ((c' ((c p).key 8)).u64 144).toNat = ((c ((c p).key 8)).u64 144).toNat + _
          rw [h.posFarm, h.paid', bal']; omega
end FarmAudit
