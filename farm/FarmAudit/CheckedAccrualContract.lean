import FarmAudit.ClaimAccrual
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser

/-- Retain the origin, so later arithmetic proofs may also use the unmodified spill slots. -/
def ClaimCallTail (s after : SvmState) : Prop :=
  ∃ r f e n v, AtIdentity .claim s e r f ∧ Run n ⟨r,815,[f],e⟩ v ∧ ClaimCall s v ∧ Finishes v after

theorem to_call (tail : IdentityTail .claim s after) : ClaimCallTail s after := by
  obtain ⟨r,f,e,atPos,ok⟩ := tail
  obtain ⟨m,first,state⟩ := read_claim_clock r atPos
  obtain ⟨_,v,second,window⟩ := prepare_accrual state
  have beforeCall := run_append first second
  obtain ⟨_,w,route,call,tail⟩ := route_accrual window (finish_tail beforeCall ok)
  exact ⟨r,f,e,_,w,atPos,run_append beforeCall route,call,tail⟩

def AccrualTail (op : FarmOp) (s after : SvmState) : Prop :=
  if op = .claim then ClaimCallTail s after else IdentityTail op s after

def PreservesAccrual (op : FarmOp) : Prop :=
  ∀ {pid c c' s after}, LeanFarms.Inv pid c → Machine s pid → (ofBuild lean_farms).on s →
    Loads c s → Stores c s after c' → Lamports c s after c' → (∀ i < 8, Full s i) →
    s.mem (dataPtr s) = op.tag → dataLen s = op.length → OldOrFresh op c s pid →
    VaultAccounts op c s → InputsCertified pid c s → AccrualTail op s after →
    (op = .exit → ∀ p d, ¬ ExitCall LeanFarms.adapter pid c s p d) → LeanFarms.Inv pid c'

theorem p4_of_accrual (ho : PreservesBody .openFarm) (hs : PreservesBody .stake)
    (hc : PreservesAccrual .claim) (he : PreservesAccrual .exit) :
    P4 (ofBuild lean_farms) LeanFarms.adapter := by
  apply p4_of_handler_preservation
  all_goals intro pid c c' s after m inv hm image ld st lam full tag len path abi ok other
  all_goals obtain ⟨hdr,vault,remaining⟩ := checked_accounts hm ld full len abi ok
  · exact ho inv hm image ld st lam full tag len hdr vault remaining other
  · exact hs inv hm image ld st lam full tag len hdr vault remaining other
  · obtain ⟨_,trace⟩ := path
    obtain ⟨facts,tail⟩ := advance_identity (Or.inl rfl) hm ld full len trace abi ok
    exact hc inv hm image ld st lam full tag len hdr (vault (by decide)) facts (to_call tail) other
  · obtain ⟨_,trace⟩ := path
    obtain ⟨facts,tail⟩ := advance_identity (Or.inr rfl) hm ld full len trace abi ok
    exact he inv hm image ld st lam full tag len hdr (vault (by decide)) facts tail other

theorem claim_call_from_entry (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 2)
    (ok : (ofBuild lean_farms).run s after) : InputsCertified pid c s ∧ ClaimCallTail s after := by
  obtain ⟨full,op,wire,len,_,_,path,abi,tail⟩ := classify_success s hm.laid ok
  rw [tag] at wire
  cases op with
  | openFarm | stake | exit => contradiction
  | claim =>
    obtain ⟨facts,rest⟩ := advance_identity (Or.inl rfl) hm ld full len path abi tail
    exact ⟨facts,to_call rest⟩
end FarmAudit.Guard
