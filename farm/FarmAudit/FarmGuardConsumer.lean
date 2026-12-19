import FarmAudit.FarmGuardContract
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser

theorem entry_accounts (hm : Machine s pid) (ld : Loads c s) (ok : (ofBuild lean_farms).run s after) :
    ∃ op : FarmOp, s.mem (dataPtr s) = op.tag ∧ OldOrFresh op c s pid ∧
      (op ≠ .openFarm → VaultAccounts op c s) ∧ Remainder op s after := by
  obtain ⟨full,op,tag,len,_,_,_,abi,tail⟩ := classify_success s hm.laid ok
  exact ⟨op,tag,checked_accounts hm ld full len abi tail⟩

theorem claim_reward_vault (hm : Machine s pid) (ld : Loads c s)
    (tag : s.mem (dataPtr s) = 2) (ok : (ofBuild lean_farms).run s after) :
    IsFarm LeanFarms.adapter pid c (keyAt s (entry s 0)) ∧
    keyAt s (entry s 4) = (c (keyAt s (entry s 0))).key 48 ∧ 165 ≤ (c (keyAt s (entry s 3))).len := by
  obtain ⟨op,wire,hdr,vault,_⟩ := entry_accounts hm ld ok
  rw [tag] at wire
  cases op with
  | openFarm | stake | exit => contradiction
  | claim => exact ⟨hdr.2,vault (by decide)⟩

theorem open_signed_empty_tag (hm : Machine s pid) (ld : Loads c s)
    (tag : s.mem (dataPtr s) = 0) (ok : (ofBuild lean_farms).run s after) :
    let k := keyAt s (entry s 0)
    Signed s k ∧ (c k).owner = pid ∧ (c k).len = 152 ∧ (c k).u64 0 = 0 := by
  obtain ⟨op,wire,hdr,_,_⟩ := entry_accounts hm ld ok
  rw [tag] at wire
  cases op with
  | claim | stake | exit => contradiction
  | openFarm => exact hdr.2
end FarmAudit.Guard
