import FarmAudit.StakeVectorStale
import FarmAudit.StakeVectorEmpty
import FarmAudit.StakeVectorSimple
import FarmAudit.StakeVectorCarry
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

def TransferTail (pid : Key) (s after : SvmState) (c : Chain) : Prop :=
  ∃ e fresh f, ∃ k : Route, ∃ z slow v due,
    WindowStart pid c s e fresh ∧ f.ret = 168 ∧
    limbValue (k.low s z) (k.high s) = sourceAccumulator s ∧
    due.toNat = (if fresh then 0 else Settle.originalDue s) ∧
    (previousAmount s fresh + deposit s).toNat = (previousAmount s fresh).toNat + (deposit s).toNat ∧
    (farmTotal s + deposit s).toNat = (farmTotal s).toNat + (deposit s).toNat ∧
    Ready k s (settled k s e fresh slow z v due) after f (k.last s) (k.low s z) (k.high s)
      (farmTotal s + deposit s) (previousAmount s fresh + deposit s) due

theorem transfer_of_accrual (hm : Machine s pid) (full : ∀ i < 8, Full s i) (work : AccrualTail pid s after c) :
    TransferTail pid s after c := by
  obtain ⟨e,fresh,f,k,z,start,ret,val,work⟩ := work
  obtain ⟨due,v,slow,r,paid,w,_,run⟩ := join_position k ret val work
  obtain ⟨old,tot⟩ := settlement_balances k s e fresh slow z v due
  obtain ⟨u,regs,a2,a3,xa,xt,_,run'⟩ := check_deposits k r ret w old tot (runI_halts run)
  obtain ⟨prev,low,high,pay⟩ := settled_fields k s e fresh slow z v due
  obtain ⟨u',regs',stake,tail⟩ := commit_farm k u regs a2 a3 prev low high (runI_halts run')
  obtain ⟨ag,cd⟩ := settled_caller k start slow z v due
  refine ⟨e,fresh,f,k,z,slow,v,due,start,ret,val,paid,a2 ▸ xa,a3 ▸ xt,?_⟩
  cases k
  · exact vector_stale hm full ag cd u' regs' stake low high pay tail
  · exact vector_empty hm full ag cd u' regs' stake low high pay tail
  · exact vector_simple hm full ag cd u' regs' stake low high pay tail
  · exact vector_carry hm full ag cd u' regs' stake low high pay tail

theorem transfer_from_entry (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 1)
    (ok : (ofBuild lean_farms).run s after) : SourceAccounts s c ∧ TransferTail pid s after c := by
  obtain ⟨src,work⟩ := accrual_from_entry hm ld tag ok
  exact ⟨src,transfer_of_accrual hm (classify_success s hm.laid ok).1 work⟩

def PreservesTransferTail : Prop :=
  ∀ {pid c c' s after}, Inv pid c → Machine s pid → (ofBuild lean_farms).on s →
    Loads c s → Stores c s after c' → Lamports c s after c' → (∀ i < 8, Full s i) →
    s.mem (dataPtr s) = FarmOp.stake.tag → dataLen s = FarmOp.stake.length →
    OldOrFresh .stake c s pid → VaultAccounts .stake c s → SourceAccounts s c → TransferTail pid s after c → Inv pid c'

theorem p4_after_transfer_prep (h : PreservesTransferTail) : P4 (ofBuild lean_farms) adapter := by
  apply p4_after_accrual
  intro pid c c' s after inv hm on ld st lam full tag len hdr vault src work
  exact h inv hm on ld st lam full tag len hdr vault src (transfer_of_accrual hm full work)

end FarmAudit.Guard.Staking
