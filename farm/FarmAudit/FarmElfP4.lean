import FarmAudit.StakeChainStep
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

/-- Every successful Stake of this build refines the standard Stake chain transition. -/
theorem elf_stake_step (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 1)
    (ok : (ofBuild lean_farms).run s after) (st : Stores c s after c') :
    StakeStep pid (Signed s) s.slot c c' (keyAt s (entry s 0)) (keyAt s (entry s 1))
      (keyAt s (entry s 2)) (keyAt s (entry s 3)) (keyAt s (entry s 4)) (deposit s).toNat := by
  obtain ⟨full,op,wire,len,_,_,_,abi,tail⟩ := classify_success s hm.laid ok
  rw [tag] at wire
  cases op with
  | openFarm | claim | exit => contradiction
  | stake =>
    obtain ⟨hdr,vault,_⟩ := checked_accounts hm ld full len abi tail
    obtain ⟨src,_⟩ := stake_from_entry hm ld tag ok
    obtain ⟨e,k,fresh,z,due,paid⟩ := paid_from_entry hm ld tag ok
    exact chain_step hm ld st full hdr (vault (by decide)) src paid

end FarmAudit.Guard.Staking
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety LeanFarms

/-- Exit liveness and exact principal recovery on chains reachable by the pinned ELF. -/
theorem elf_p4 : P4 (ofBuild lean_farms) adapter := by
  apply Guard.Staking.p4_from_stake_entry
  intro pid c c' s after inv hm _ ld st _ tag ok
  exact inv_stake inv (Guard.Staking.elf_stake_step hm ld tag ok st)
end FarmAudit
