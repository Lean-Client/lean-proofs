import FarmAudit.StakePositionFork
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser
attribute [local simp] step Src.get alu64 jumpTaken Spec.set

theorem reject_settlement (k : Route) (ret : f.ret = 168) (back : g.ret = k.returnPC)
    (code : r 1 = 0x1800000000) (h : Halts lean_farms.insns ⟨r,772,[g,f],e⟩ (.exit 0 after)) : False := by
  cases k <;> simp only [Route.returnPC] at back
  all_goals iterate 5 (rw [halts_iff] at h; simp [code,back,ret] at h)

theorem high_mark_guard (k : Route) (ret : f.ret = 168) (back : g.ret = k.returnPC)
    (h : Halts lean_farms.insns ⟨r,712,[g,f],e⟩ (.exit 0 after)) :
    r 7 ≤ r 3 ∧ Halts lean_farms.insns ⟨r,716,[g,f],e⟩ (.exit 0 after) := by
  by_cases bound : r 7 ≤ r 3
  · rw [halts_iff] at h; simp [bound] at h; exact ⟨bound,h⟩
  · iterate 3 (rw [halts_iff] at h; simp [bound] at h)
    exact (reject_settlement k ret back rfl h).elim

end FarmAudit.Guard.Staking
