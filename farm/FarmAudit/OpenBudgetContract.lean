import FarmAudit.OpenScheduleBudget
namespace FarmAudit.Guard.Opening
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

def BudgetReady (s after : SvmState) : Prop :=
  s.slot ≤ begins s ∧ begins s < ends s ∧ 0 < budgetOf s (dataPtr s) ∧ budgetOf s (dataPtr s) < 2^64 ∧
  ∃ e f u, f.ret = 191 ∧ InputAgrees s e ∧ e.slot = s.slot ∧ e.cpiHandler = s.cpiHandler ∧
    (∃ r : Nat → UInt64, Saved .openFarm s e (r 6) (r 7) (r 8) (r 9)) ∧
    AtWrite s u ∧ (u 3).toNat = budgetOf s (dataPtr s) ∧ Finishes ⟨u,1861,[f],withClock s e⟩ after

theorem schedule_ready (hm : Machine s pid) (full : Full s 4) (pre : BeforeSchedule s after) :
    BudgetReady s after := by
  obtain ⟨⟨e,f,ret,ag,slot,handler,r,saved,sp,h⟩⟩ := pre
  obtain ⟨u,path,b⟩ := clock_path (f := f) hm full ag slot r sp saved
  obtain ⟨_,rest⟩ := finish_tail path (halts_run h)
  obtain ⟨st,ed,nz,eq,w,args,tail⟩ := accepted_budget u b ret (runI_halts rest)
  exact ⟨st,ed,nz,eq ▸ (product s).toNat_lt,e,f,w,ret,ag,slot,handler,⟨r,saved⟩,args,
    (congrArg UInt64.toNat args.budget).trans eq,halts_run tail⟩

theorem open_budget_from_entry (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 0)
    (ok : (ofBuild lean_farms).run s after) : CheckedOpen pid s c ∧ BudgetReady s after := by
  obtain ⟨checked,pre⟩ := open_checked_from_entry hm ld tag ok
  exact ⟨checked,schedule_ready hm ((classify_success s hm.laid ok).1 4 (by decide)) pre⟩

def PreservesOpenBudget : Prop :=
  ∀ {pid c c' s after}, Inv pid c → Machine s pid → (ofBuild lean_farms).on s →
    Loads c s → Stores c s after c' → Lamports c s after c' → (∀ i < 8, Full s i) →
    s.mem (dataPtr s) = FarmOp.openFarm.tag → dataLen s = FarmOp.openFarm.length →
    CheckedOpen pid s c → BudgetReady s after → Inv pid c'

theorem p4_after_budget (ho : PreservesOpenBudget) (hs : PreservesBody .stake) :
    P4 (ofBuild lean_farms) adapter := by
  refine p4_of_handler_preservation ?_ ?_ Pay.Invoke.elf_claim_preserves_at ?_
  all_goals intro pid c c' s after m inv hm image ld st lam full tag len path abi ok other
  · obtain ⟨_,path⟩ := path
    obtain ⟨checked,pre⟩ := from_handler hm ld full len path abi ok
    exact ho inv hm image ld st lam full tag len checked (schedule_ready hm (full 4 (by decide)) pre)
  · obtain ⟨hdr,vault,rem⟩ := checked_accounts hm ld full len abi ok
    exact hs inv hm image ld st lam full tag len hdr vault rem other
  · obtain ⟨_,path⟩ := path
    obtain ⟨hdr,vault,_⟩ := checked_accounts hm ld full len abi ok
    obtain ⟨facts,tail⟩ := advance_identity (Or.inr rfl) hm ld full len path abi ok
    exact inv_exit inv (Exit.lift_after_checks hm ld st full hdr (vault (by decide)) facts tail)

end FarmAudit.Guard.Opening
