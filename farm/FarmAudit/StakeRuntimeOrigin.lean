import FarmAudit.StakePositionContract
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser

structure Runtime (s e : SvmState) : Prop where
  slot : e.slot = s.slot
  handler : e.cpiHandler = s.cpiHandler

private theorem last_env {code : Array Insn} (h : step code m = .exit rc after) : m.env = after := by
  unfold step at h
  simp only at h
  split at h
  all_goals first | contradiction | skip
  all_goals try simp only at h
  all_goals repeat' (split at h <;> (try simp only at h))
  all_goals first | contradiction | (cases h; rfl)

private theorem exit_runtime {code : Array Insn} (h : Halts code m o) :
    ∀ {rc after}, o = .exit rc after → Runtime m.env after := by
  induction h with
  | next hs _ ih =>
    intro rc after ho
    have rest := ih ho
    exact ⟨rest.slot.trans (Clock.step_keeps_slot hs),rest.handler.trans (step_keeps_handler hs)⟩
  | stop hs _ =>
    intro rc after ho
    obtain rfl := last_env (hs.trans ho)
    exact ⟨rfl,rfl⟩

theorem shared_runtime (entryRun : (ofBuild lean_farms).run s after) (tail : Finishes m after) :
    Runtime s m.env := by
  obtain ⟨_,h⟩ := entryRun
  have input : Runtime s after := exit_runtime (runI_halts h) rfl
  obtain ⟨_,k⟩ := tail
  have now := exit_runtime (runI_halts k) rfl
  exact ⟨now.slot.symm.trans input.slot,now.handler.symm.trans input.handler⟩

end FarmAudit.Guard.Staking
