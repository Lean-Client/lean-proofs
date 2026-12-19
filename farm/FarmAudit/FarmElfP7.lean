import FarmAudit.FarmElfSteps
namespace FarmAudit
open LeanSVM Kit Spec.Built FarmSafety LeanFarms

theorem elf_p7 : P7 (ofBuild lean_farms) adapter := by
  refine ⟨fun _ _ _ => rfl, fun pid c c' sg slot hr hs => ?_⟩
  have hi := elf_reach hr
  have hstep := elf_step hs
  -- a position other than the one a step is about keeps its record
  have same : ∀ {f pp t v : Key}, Touch pid c c' f pp t v → ∀ p, PosAcc pid (c p) → p ≠ pp →
      (c' p).key 8 = (c p).key 8 ∧ qAmt (c' p) = qAmt (c p) ∧ qMark (c' p) = qMark (c p) ∧ qRew (c' p) = qRew (c p) :=
    fun T p hp hne => ⟨(T.posEq p hp hne).farm, (T.posEq p hp hne).amt, (T.posEq p hp hne).mark, (T.posEq p hp hne).rew⟩
  -- a step that is about no new position makes no position
  have old : ∀ {f pp t v : Key}, Touch pid c c' f pp t v → ∀ p, p ≠ pp → IsPos adapter pid c' p → IsPos adapter pid c p :=
    fun T p hne hp' => by
      obtain ⟨h1, h2⟩ := isPos_iff.mp hp'
      have h1' := (T.posAcc p hne).mp h1
      exact isPos_iff.mpr ⟨h1', hi.posFarm p h1'⟩
  refine ⟨fun p hp hp' => ?_, fun p hnp hp' => ?_⟩
  · obtain ⟨hP, hFa⟩ := isPos_iff.mp hp
    cases hstep with
    | @openFarm f u t v sv A h =>
      exact Or.inl (same (open_touch h).1 p hP (fun e => by
        have := hP.2.1; rw [e, h.wasNew.2.1] at this; exact absurd this (by decide)))
    | @stake f pp u t v amt h =>
      by_cases e : p = pp
      · refine Or.inr ?_
        rw [e] at hP ⊢
        have lf' : (c' f).len = 152 := h.farm'.2.1.trans h.farm.2.1
        have eEnd : aEnd (c' f) = aEnd (c f) := by unfold aEnd; rw [h.farm'.f64 lf' 96]
        have eScale : aScale (c' f) = aScale (c f) := rfl
        have hne : (c pp).u64 0 ≠ 0 := hP.2.2 ▸ posMagic_ne
        have hfk : (c pp).key 8 = f := by
          rcases h.posCase with h0 | ⟨-, hfk, -⟩
          · exact absurd h0 hne
          · exact hfk
        have pr : priorOf (c pp) = tri (c pp) := by unfold priorOf; simp [hne]; rfl
        show adapter.owed (c' ((c' pp).key 8)) (c' pp) slot ≤ adapter.owed (c ((c pp).key 8)) (c pp) slot
        rw [h.pos'.2.1, hfk, owed_def, owed_def, sched_idem slot eEnd h.last' h.acc']
        have e1 : qMark (c' pp) = (sched (c f) slot).2.1 := h.mark'
        have e2 : qRew (c' pp) = (priorOf (c pp)).2.2 +
            earnedSpec (priorOf (c pp)).1 (priorOf (c pp)).2.1 (sched (c f) slot).2.1 (aScale (c f)) := h.rewards'
        rw [e1, earnedSpec_self, e2, pr]
        exact Nat.le_refl _
      · exact Or.inl (same (stake_touch hi h).1 p hP e)
    | @claim f pp u t v A h =>
      by_cases e : p = pp
      · refine Or.inr ?_
        rw [e]
        have lf' : (c' f).len = 152 := h.farm'.2.1.trans h.farm.2.1
        have lp' : (c' pp).len = 104 := h.pos'.2.1.trans h.pos.2.1
        have eEnd : aEnd (c' f) = aEnd (c f) := by unfold aEnd; rw [h.farm'.f64 lf' 96]
        have k8 : (c' pp).key 8 = (c pp).key 8 := h.pos'.fkey lp' 8
        show adapter.owed (c' ((c' pp).key 8)) (c' pp) slot ≤ _
        rw [k8, h.posFarm, owed_def, sched_idem slot eEnd h.last' h.acc']
        have e1 : qRew (c' pp) = 0 := by unfold qRew; rw [h.rewards']; rfl
        have e2 : qMark (c' pp) = (sched (c f) slot).2.1 := h.mark'
        rw [e1, e2, earnedSpec_self]
        exact Nat.zero_le _
      · exact Or.inl (same (claim_touch hi h).1 p hP e)
    | @exit f pp u t v A h =>
      by_cases e : p = pp
      · refine Or.inr ?_
        rw [e]
        have lp' : (c' pp).len = 104 := h.pos'.2.1.trans h.pos.2.1
        have k8 : (c' pp).key 8 = (c pp).key 8 := h.pos'.fkey lp' 8
        have e1 : qRew (c' pp) = qRew (c pp) := by unfold qRew; rw [h.pos'.f64 lp' 96]
        have e0 : qAmt (c' pp) = 0 := by unfold qAmt; rw [h.amount']; rfl
        show adapter.owed (c' ((c' pp).key 8)) (c' pp) slot ≤ adapter.owed (c ((c pp).key 8)) (c pp) slot
        rw [k8, owed_def, owed_def, e1, e0]
        have z : ∀ m a S, earnedSpec 0 m a S = 0 := fun m a S => by unfold earnedSpec; simp
        rw [z]
        exact Nat.le_add_right _ _
      · exact Or.inl (same (exit_touch hi h).1 p hP e)
  · cases hstep with
    | @openFarm f u t v sv A h =>
      exact absurd (old (open_touch h).1 p (fun e => by
        have := (isPos_iff.mp hp').1.2.1; rw [e, h.farm'.1.2.1] at this; exact absurd this (by decide)) hp') hnp
    | @stake f pp u t v amt h =>
      by_cases e : p = pp
      · rw [e] at hnp ⊢
        have lf' : (c' f).len = 152 := h.farm'.2.1.trans h.farm.2.1
        have eEnd : aEnd (c' f) = aEnd (c f) := by unfold aEnd; rw [h.farm'.f64 lf' 96]
        have pr : priorOf (c pp) = (0, 0, 0) := by
          rcases h.posCase with h0 | ⟨hm, hfk, -⟩
          · unfold priorOf; simp [h0]
          · exact absurd (isPos_iff.mpr ⟨⟨h.posAcc.1, h.posAcc.2, hm⟩, by rw [hfk]; exact h.farm⟩) hnp
        show adapter.owed (c' ((c' pp).key 8)) (c' pp) slot = 0
        rw [h.pos'.2.1, owed_def, sched_idem slot eEnd h.last' h.acc']
        have e1 : qMark (c' pp) = (sched (c f) slot).2.1 := h.mark'
        have e2 : qRew (c' pp) = (priorOf (c pp)).2.2 +
            earnedSpec (priorOf (c pp)).1 (priorOf (c pp)).2.1 (sched (c f) slot).2.1 (aScale (c f)) := h.rewards'
        rw [e1, earnedSpec_self, e2, pr]
        unfold earnedSpec; simp
      · exact absurd (old (stake_touch hi h).1 p e hp') hnp
    | @claim f pp u t v A h =>
      by_cases e : p = pp
      · exact absurd (e ▸ isPos_iff.mpr ⟨h.pos, by rw [h.posFarm]; exact h.farm⟩) hnp
      · exact absurd (old (claim_touch hi h).1 p e hp') hnp
    | @exit f pp u t v A h =>
      by_cases e : p = pp
      · exact absurd (e ▸ isPos_iff.mpr ⟨h.pos, by rw [h.posFarm]; exact h.farm⟩) hnp
      · exact absurd (old (exit_touch hi h).1 p e hp') hnp
end FarmAudit
