import FarmAudit.FarmElfP4
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety LeanFarms Guard Parser

theorem elf_step (h : Step (ofBuild lean_farms) pid sg slot c c') : FarmStep pid sg slot c c' := by
  obtain ⟨s,after,hm,hsg,rfl,ld,_,ok,st,_⟩ := h
  have eq : sg = Signed s := funext fun k => propext (hsg k)
  subst sg
  obtain ⟨_,op,wire,_⟩ := classify_success s hm.laid ok
  cases op with
  | openFarm => exact .openFarm (Opening.open_step_from_entry hm ld st wire ok)
  | stake => exact .stake (Staking.elf_stake_step hm ld wire ok st)
  | claim => exact .claim (Pay.Invoke.elf_claim_step hm ld wire ok st)
  | exit => exact .exit (Exit.elf_exit_step hm ld wire ok st)

theorem elf_reach (h : Reach (ofBuild lean_farms) pid c) : Inv pid c := by
  induction h with
  | init c init => exact inv_init init
  | step _ hs ih => exact inv_step ih (elf_step hs)
  | env _ env ih => exact inv_env ih env
end FarmAudit
