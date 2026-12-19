import FarmAudit.OpenFundingPrepare
import FarmAudit.OpenFundingEffect
namespace FarmAudit.Guard.Opening
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms
open Funding (packet)

structure FundedAt (s e after : SvmState) (f : Frame) (u : Nat → UInt64) : Prop where
  ret : f.ret = 191
  agreement : InputAgrees s e
  clock : e.slot = s.slot
  handler : e.cpiHandler = s.cpiHandler
  saved : ∃ r : Nat → UInt64, Saved .openFarm s e (r 6) (r 7) (r 8) (r 9)
  farm : u 6 = entry s 0
  reward : u 9 = entry s 3
  stack : u 10 = 0x200002000
  paid : Funding.PaidTransfer (packet s e) (packet s e).afterCpi
  continued : Finishes ⟨u,1909,[f],(packet s e).afterCpi⟩ after

def Funded (s after : SvmState) : Prop :=
  s.slot ≤ begins s ∧ begins s < ends s ∧ 0 < budgetOf s (dataPtr s) ∧ budgetOf s (dataPtr s) < 2^64 ∧
  (product s).toNat = budgetOf s (dataPtr s) ∧ ∃ e f u, FundedAt s e after f u

private theorem image_handler (base : SvmState) (ws : List StackWrite) :
    (image base ws).cpiHandler = base.cpiHandler := by
  induction ws with
  | nil => rfl
  | cons w tail ih => cases w <;> exact ih

theorem fund_from_budget (hm : Machine s pid) (ld : Loads c s) (full : ∀ i < 8, Full s i)
    (ck : CheckedOpen pid s c) (ready : BudgetReady s after) : Funded s after := by
  obtain ⟨st,en,pos,lim,e,f,r,ret,ag,slot,handler,⟨old,saved⟩,aw,amount,ok⟩ := ready
  let x := packet s e
  have rg : Funding.Region x := ⟨fun i hi => (hm.laid.2 i (Nat.le_of_lt (full i hi).1)).1⟩
  obtain ⟨v,p1,rr⟩ := initialize_record (f := f) hm full ag r aw
  obtain ⟨w,p2,regs,farm,reward⟩ := Funding.prepare (f := f) v rr (Funding.spills saved)
  have stack : [f].map Frame.ret = [191] := by simp [ret]
  obtain ⟨u0,_,p3,stk,rfl,entered⟩ := Funding.traceEnterTransfer x rg w [f] regs stack
  obtain ⟨u1,_,_,p4,_,rfl,call⟩ := Funding.finish_packet x rg _ _ entered stk
  have tail := finish_tail p4 (finish_tail p3 (finish_tail p2 (finish_tail p1 ok)))
  obtain ⟨z,inv,u,rest,cont⟩ := Funding.accepted x u1 _ f call rfl ret tail
  have hh : x.cpiState.cpiHandler = s.cpiHandler  := by
    exact (image_handler _ (Funding.writesInvokeFrame x)).trans ((image_handler _ (recordWrites s)).trans
      ((image_handler _ (clockWrites _)).trans ((image_handler e (scheduleWrites s)).trans handler)))
  have sf : SuffixAgrees x.initial x.base := Funding.initial_suffix (s := s) (e := e) hm full ag
  have paid := Funding.paid_transfer (after := x.afterCpi) x hm ld full sf hh z inv ck.2.1.program ck.2.1.mint
  exact ⟨st,en,pos,lim,(congrArg UInt64.toNat aw.budget).symm.trans amount,e,f,u,ret,ag,slot,handler,⟨old,saved⟩,
    rest.six.trans farm,rest.nine.trans reward,rest.sp.trans regs.r10,paid,cont⟩

theorem open_funded_from_entry (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 0)
    (ok : (ofBuild lean_farms).run s after) : CheckedOpen pid s c ∧ Funded s after := by
  obtain ⟨ck,ready⟩ := open_budget_from_entry hm ld tag ok
  exact ⟨ck,fund_from_budget hm ld (classify_success s hm.laid ok).1 ck ready⟩

def PreservesFunded : Prop :=
  ∀ {pid c c' s after}, Inv pid c → Machine s pid → (ofBuild lean_farms).on s →
    Loads c s → Stores c s after c' → Lamports c s after c' → (∀ i < 8, Full s i) →
    s.mem (dataPtr s) = FarmOp.openFarm.tag → dataLen s = FarmOp.openFarm.length →
    CheckedOpen pid s c → Funded s after → Inv pid c'

theorem p4_after_funding_transfer (ho : PreservesFunded) (hs : PreservesBody .stake) : P4 (ofBuild lean_farms) adapter := by
  apply p4_after_budget _ hs
  intro pid c c' s after inv hm img ld stores lam full tag len ck ready
  exact ho inv hm img ld stores lam full tag len ck (fund_from_budget hm ld full ck ready)

end FarmAudit.Guard.Opening
