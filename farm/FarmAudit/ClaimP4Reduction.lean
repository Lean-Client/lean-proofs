import FarmAudit.ElfClaimSafety
namespace FarmAudit.Guard.Pay.Invoke
open LeanSVM Spec Spec.Built FarmSafety Parser

private theorem finish_from_prefix (trace : Run n m v) (ok : Finishes v after) : Finishes m after := by
  induction trace with
  | zero => exact ok
  | snoc _ step ih =>
    obtain ⟨fuel, tail⟩ := ok
    exact ih ⟨fuel+1, by simpa only [runI,step] using tail⟩

/-- Discharges the actual Claim branch of the pinned ELF's P4 reduction. -/
theorem elf_claim_preserves_at : PreservesAt .claim := by
  intro pid c c' s after m inv hm _ ld st _ _ tag _ path _ ok _
  obtain ⟨_, trace⟩ := path
  exact elf_claim_preserves_inv hm ld tag (finish_from_prefix trace ok) st inv

/-- The remaining hypotheses are the already-reduced Open, Stake, and nonstandard Exit bodies. -/
theorem p4_after_claim (ho : PreservesBody .openFarm) (hs : PreservesBody .stake)
    (he : PreservesVerified .exit) : P4 (ofBuild lean_farms) LeanFarms.adapter := by
  refine p4_of_handler_preservation ?_ ?_ elf_claim_preserves_at ?_
  all_goals intro pid c c' s after m inv hm image ld st lam full tag len path abi ok other
  all_goals obtain ⟨hdr,vault,remaining⟩ := checked_accounts hm ld full len abi ok
  · exact ho inv hm image ld st lam full tag len hdr vault remaining other
  · exact hs inv hm image ld st lam full tag len hdr vault remaining other
  · obtain ⟨_,trace⟩ := path
    obtain ⟨facts,tail⟩ := advance_identity (Or.inr rfl) hm ld full len trace abi ok
    exact he inv hm image ld st lam full tag len hdr (vault (by decide)) facts tail other

end FarmAudit.Guard.Pay.Invoke
