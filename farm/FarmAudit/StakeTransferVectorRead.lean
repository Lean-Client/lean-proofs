import FarmAudit.StakeTransferEnter
namespace FarmAudit.Guard.Staking
open LeanSVM Spec FarmSafety Parser
theorem transfer_accounts (hm : Machine s pid) (full : ∀ i < 8, Full s i) (k : Route)
    (e : SvmState) (last lo hi total amt due : UInt64) :
    let t := recordImage s e (transferWrites k s last lo hi total amt due)
    t.readU64 k.vector = entry s 3 ∧ t.readU64 (k.vector+8) = entry s 5 ∧
    t.readU64 (k.vector+16) = entry s 4 ∧ t.readU64 (k.vector+24) = entry s 2 := by
  refine ⟨read_record hm full (.frame k.vector) _ ?_,read_record hm full (.frame (k.vector+8)) _ ?_,
    read_record hm full (.frame (k.vector+16)) _ ?_,read_record hm full (.frame (k.vector+24)) _ ?_⟩
  all_goals cases k <;> rfl
end FarmAudit.Guard.Staking
