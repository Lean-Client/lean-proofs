import FarmAudit.ExitHistory
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

theorem unchanged_rewards (A : Adapter) (pid : Key) (c : Chain) : SameButRewards A pid c c :=
  fun _ => ⟨fun _ => ⟨rfl,rfl,fun _ _ _ => rfl⟩,fun _ => ⟨rfl,rfl,fun _ _ _ => rfl⟩,fun _ _ => rfl⟩

theorem observed_exit_preserves {sg : Key → Prop} (hi : LeanFarms.Inv pid c) (hm : Machine s pid)
    (sign : ∀ k, sg k ↔ Signed s k) (loads : Loads c s) (store : Stores c s after c')
    (call : ExitCall LeanFarms.adapter pid c s p d) (run : (ofBuild lean_farms).run s after) :
    LeanFarms.Inv pid c' := by
  have facts := principal_after_rewards hi (unchanged_rewards _ _ _) call.pos.2
  exact LeanFarms.inv_exit hi (lift_observed_exit hm loads store call facts sign (observed_delta hm loads call facts run))

/-- Only successful build transitions outside the certified exit class remain for induction. -/
def OtherStepsPreserve : Prop :=
  ∀ {pid c c' s after}, LeanFarms.Inv pid c → Machine s pid → (ofBuild lean_farms).on s →
    Loads c s → (ofBuild lean_farms).run s after → Stores c s after c' → Lamports c s after c' →
    (∀ p d, ¬ ExitCall LeanFarms.adapter pid c s p d) → LeanFarms.Inv pid c'

theorem reachable_inv (other : OtherStepsPreserve) (reach : Reach (ofBuild lean_farms) pid c) :
    LeanFarms.Inv pid c := by
  induction reach with
  | init c h => exact LeanFarms.inv_init h
  | env _ h ih => exact LeanFarms.inv_env ih h
  | @step cprev cnext sg slot _ step ih =>
    obtain ⟨s,after,hm,sign,_,loads,on,run,store,lam⟩ := step
    by_cases ex : ∃ p d, ExitCall LeanFarms.adapter pid cprev s p d
    · obtain ⟨p,d,call⟩ := ex
      exact observed_exit_preserves ih hm sign loads store call run
    · exact other ih hm on loads run store lam (fun p d h => ex ⟨p,d,h⟩)

theorem p4_of_other_steps (other : OtherStepsPreserve) : P4 (ofBuild lean_farms) LeanFarms.adapter := by
  intro pid c reach c₂ same s p d hm _ loads live call
  exact exit_after_rewards (reachable_inv other reach) same hm loads live call
end FarmAudit
