import FarmAudit.FarmElfSteps
namespace FarmAudit
open LeanSVM Kit Spec.Built FarmSafety LeanFarms

theorem elf_p2 : P2 (ofBuild lean_farms) adapter := by
  intro pid c c' sg slot hr hs
  have hi := elf_reach hr
  have hstep := elf_step hs
  refine ⟨fun v hv => step_held hi hstep hv, fun v hv hlt => ?_, fun t0 ht hn hlt => ?_⟩
  · rcases held_decrease hi hstep hv hlt with ⟨f, p, u, t, A, h⟩ | ⟨f, p, u, t, A, h⟩
    · -- an Exit: the position's stake leaves its stake vault
      have If := hi.farm f h.farm
      have lf' : (c' f).len = 152 := h.farm'.2.1.trans h.farm.2.1
      have lp' : (c' p).len = 104 := h.pos'.2.1.trans h.pos.2.1
      have c1 : (c ((c p).key 8)).key 16 = v := by rw [h.posFarm]; exact h.vault.symm
      have c2 : ¬ (c ((c p).key 8)).key 48 = v := by rw [h.posFarm, h.vault]; exact fun e => If.vaultsNe e.symm
      have k8 : (c' p).key 8 = (c p).key 8 := h.pos'.fkey lp' 8
      have d1 : (c' ((c' p).key 8)).key 16 = v := by rw [k8, h.posFarm, h.farm'.fkey lf' 16]; exact h.vault.symm
      have d2 : ¬ (c' ((c' p).key 8)).key 48 = v := by
        rw [k8, h.posFarm, h.farm'.fkey lf' 48, h.vault]; exact fun e => If.vaultsNe e.symm
      have z : ((c' p).u64 72).toNat = 0 := by rw [h.amount']; rfl
      obtain ⟨-, bal'⟩ := h.move.took (le72 hv.1.le)
      refine ⟨p, isPos_iff.mpr ⟨h.pos, by rw [h.posFarm]; exact h.farm⟩, by
        show sg ((c p).key 40); rw [h.posOwner]; exact h.signed, ?_⟩
      show _ + ((if (c' ((c' p).key 8)).key 16 = v then ((c' p).u64 72).toNat else 0) +
          (if (c' ((c' p).key 8)).key 48 = v then adapter.owed (c' ((c' p).key 8)) (c' p) slot else 0)) ≤
        (if (c ((c p).key 8)).key 16 = v then ((c p).u64 72).toNat else 0) +
          (if (c ((c p).key 8)).key 48 = v then adapter.owed (c ((c p).key 8)) (c p) slot else 0)
      simp only [c1, c2, d1, d2, ↓reduceIte, z, bal']
      omega
    · -- a Claim: what the position is owed leaves its reward vault
      have If := hi.farm f h.farm
      have lf' : (c' f).len = 152 := h.farm'.2.1.trans h.farm.2.1
      have lp' : (c' p).len = 104 := h.pos'.2.1.trans h.pos.2.1
      have c1 : ¬ (c ((c p).key 8)).key 16 = v := by rw [h.posFarm, h.vault]; exact If.vaultsNe
      have c2 : (c ((c p).key 8)).key 48 = v := by rw [h.posFarm]; exact h.vault.symm
      have k8 : (c' p).key 8 = (c p).key 8 := h.pos'.fkey lp' 8
      have d1 : ¬ (c' ((c' p).key 8)).key 16 = v := by
        rw [k8, h.posFarm, h.farm'.fkey lf' 16, h.vault]; exact If.vaultsNe
      have d2 : (c' ((c' p).key 8)).key 48 = v := by rw [k8, h.posFarm, h.farm'.fkey lf' 48]; exact h.vault.symm
      have eEnd : aEnd (c' f) = aEnd (c f) := by unfold aEnd; rw [h.farm'.f64 lf' 96]
      have o' : adapter.owed (c' ((c' p).key 8)) (c' p) slot = 0 := by
        rw [k8, h.posFarm, owed_def, sched_idem slot eEnd h.last' h.acc']
        have e1 : qRew (c' p) = 0 := by unfold qRew; rw [h.rewards']; rfl
        have e2 : qMark (c' p) = (sched (c f) slot).2.1 := h.mark'
        rw [e1, e2, earnedSpec_self]
      obtain ⟨hle, bal'⟩ := h.move.took (le72 hv.1.le)
      refine ⟨p, isPos_iff.mpr ⟨h.pos, by rw [h.posFarm]; exact h.farm⟩, by
        show sg ((c p).key 40); rw [h.posOwner]; exact h.signed, ?_⟩
      show _ + ((if (c' ((c' p).key 8)).key 16 = v then ((c' p).u64 72).toNat else 0) +
          (if (c' ((c' p).key 8)).key 48 = v then adapter.owed (c' ((c' p).key 8)) (c' p) slot else 0)) ≤
        (if (c ((c p).key 8)).key 16 = v then ((c p).u64 72).toNat else 0) +
          (if (c ((c p).key 8)).key 48 = v then adapter.owed (c ((c p).key 8)) (c p) slot else 0)
      simp only [c1, c2, d1, d2, ↓reduceIte, o', bal']
      rw [h.posFarm]
      omega
  · rcases other_decrease hi hstep ht hn hlt with ⟨f, p, u, v, amt, h⟩ | ⟨f, u, v, sv, A, h⟩
    · -- a Stake: what leaves the user's account arrives in the stake vault and is added to the position
      obtain ⟨T, hv, -⟩ := stake_touch hi h
      have lf' : (c' f).len = 152 := h.farm'.2.1.trans h.farm.2.1
      obtain ⟨hle, bal'⟩ := h.move.took (le72 h.tokLen)
      have gave := h.move.gave (le72 hv.1.le)
      have hF' : FarmAcc pid (c' f) := (farmAcc_iff h.farm').mpr h.farm
      refine ⟨v, (T.held v hv).1, by rw [gave, bal']; omega, Or.inl ⟨p, isPos_iff.mpr ⟨h.pos'.1, by
        rw [h.pos'.2.1]; exact hF'⟩, by show sg ((c' p).key 40); rw [h.pos'.2.2]; exact h.signed, by
        show (c' ((c' p).key 8)).key 16 = v
        rw [h.pos'.2.1, h.farm'.fkey lf' 16]; exact h.vault.symm, fun hpos => ?_, fun hnpos => ?_⟩⟩
      · have hne : (c p).u64 0 ≠ 0 := (isPos_iff.mp hpos).1.2.2 ▸ posMagic_ne
        have e : (priorOf (c p)).1 = ((c p).u64 72).toNat := by unfold priorOf; simp [hne]
        show ((c' p).u64 72).toNat = ((c p).u64 72).toNat + _
        rw [h.amount', e, bal']; omega
      · have e : (priorOf (c p)).1 = 0 := by
          rcases h.posCase with h0 | ⟨hm, hfk, -⟩
          · unfold priorOf; simp [h0]
          · exact absurd (isPos_iff.mpr ⟨⟨h.posAcc.1, h.posAcc.2, hm⟩, by rw [hfk]; exact h.farm⟩) hnpos
        show ((c' p).u64 72).toNat = _
        rw [h.amount', e, bal']; omega
    · -- an Open: what leaves the funder's account is the new farm's budget, in its reward vault
      obtain ⟨T, hv, -⟩ := open_touch h
      obtain ⟨hle, bal'⟩ := h.move.took (le72 h.tokLen)
      have gave := h.move.gave (le72 hv.1.le)
      have notF : ¬ FarmAcc pid (c f) := fun hf => farmMagic_ne (hf.2.2.symm.trans h.wasNew.2.2)
      exact ⟨v, (T.held v hv).1, by rw [gave, bal']; omega,
        Or.inr ⟨f, notF, h.farm'.1, h.farm'.2.2, by rw [bal']; omega⟩⟩
end FarmAudit
