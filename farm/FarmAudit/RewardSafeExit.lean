import FarmAudit.PrincipalExit
import Proof.Farm.Forward
import LeanFarms.Steps
namespace FarmAudit
open LeanSVM FarmSafety Spec.Built

/-- The machine and Stores postcondition with unrestricted replacement of reward bytes. -/
theorem exit_after_rewards (hi : LeanFarms.Inv pid c)
    (same : SameButRewards LeanFarms.adapter pid c c₂)
    (machine : Machine s pid) (loads : Loads c₂ s)
    (live : TransferCheckedLive s.cpiHandler (Signed s) pid)
    (call : ExitCall LeanFarms.adapter pid c₂ s p d) :
    ∃ after, (ofBuild lean_farms).run s after ∧ ∀ c', Stores c₂ s after c' →
      stakeOf LeanFarms.adapter c' p = 0 ∧
      tokenAmount (c' d) = tokenAmount (c₂ d) + stakeOf LeanFarms.adapter c₂ p :=
  Principal.exit_principal machine loads call (principal_after_rewards hi same call.pos.2) live

theorem build_exit_source_chains :
    P4Build (Reach (ofSource LeanFarms.entrypoint)) lean_farms LeanFarms.adapter := by
  intro pid c reach c₂ same s p d machine _ loads live call
  exact exit_after_rewards (LeanFarms.inv_reach reach) same machine loads live call
end FarmAudit
