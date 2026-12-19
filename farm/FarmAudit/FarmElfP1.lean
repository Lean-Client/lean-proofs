import FarmAudit.FarmElfSteps
namespace FarmAudit
open LeanSVM Kit Spec.Built FarmSafety LeanFarms

theorem elf_p1 : P1 (ofBuild lean_farms) adapter := by
  intro pid c c' sg slot hr hs
  have hi := elf_reach hr
  have hstep := elf_step hs
  refine ⟨fun f0 hf0 => ?_, fun q hq hns => ?_⟩
  · obtain ⟨rs, hse, hrs⟩ := step_farm hi hstep hf0
    obtain ⟨a, b, d, e, g, -⟩ := farm_frozen hse hrs hf0
    exact ⟨a, b, d, e, g⟩
  · obtain ⟨hqP, hqF⟩ := isPos_iff.mp hq
    have hS := step_pos hi hstep hqP hns
    have E := posEq_of_same hS (hS.2.1.trans hqP.2.1)
    obtain ⟨rs, hse, hrs⟩ := step_farm hi hstep hqF
    obtain ⟨hF', -, -, -, -, -, eScale, -, -⟩ := farm_frozen hse hrs hqF
    have hP' : PosAcc pid (c' q) := (posAcc_iff (SameExcept.of_same hS [])).mpr hqP
    refine ⟨isPos_iff.mpr ⟨hP', by rw [E.farm]; exact hF'⟩, E.farm, E.owner, E.amt, ?_⟩
    show adapter.owed (c ((c q).key 8)) (c q) slot ≤ adapter.owed (c' ((c' q).key 8)) (c' q) slot
    rw [E.farm, owed_def, owed_def, E.rew, E.amt, E.mark, eScale]
    refine Nat.add_le_add_left ?_ _
    rcases step_acc hi hstep hqF ⟨hqP, rfl⟩ hns with h0 | hle
    · rw [h0]; unfold earnedSpec; simp
    · exact earnedSpec_mono _ _ _ hle
end FarmAudit
