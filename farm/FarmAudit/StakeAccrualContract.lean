import FarmAudit.StakeSettlementGuard
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

/-- Successful fresh positions bypass the settlement helper. Existing positions enter it and
    load the old stake, both accumulator marks and their previous pending reward. -/
def PositionWork (k : Route) (s base after : SvmState) (fresh : Bool) (f : Frame) (lo hi : UInt64) : Prop :=
  if fresh then
    ∃ u, WindowRegs s u ∧ Finishes ⟨u,k.joinPC,[f],(prepared k s base true).writeU64 k.dueAddr 0⟩ after
  else
    ∃ u g, g.ret = k.returnPC ∧ g.r6 = entry s 0 ∧ g.r7 = entry s 1 ∧ g.r8 = entry s 2 ∧
      g.r9 = s.readU64 (dataPtr s+1) ∧ g.r10 = 0x200002000 ∧
      u 2 = lo ∧ u 3 = hi ∧ u 4 = amount s ∧ u 5 = markLo s ∧ u 6 = 0x200001ff8 ∧
      u 7 = markHi s ∧ u 8 = pending s ∧ u 10 = 0x200003000 ∧
      markHi s ≤ hi ∧ Finishes ⟨u,716,[g,f],prepared k s base false⟩ after

def AccrualTail (pid : Key) (s after : SvmState) (c : Chain) : Prop :=
  ∃ e fresh f, ∃ k : Route, ∃ z, WindowStart pid c s e fresh ∧ f.ret = 168 ∧
    limbValue (k.low s z) (k.high s) = sourceAccumulator s ∧
    PositionWork k s (k.memory s e fresh z) after fresh f (k.low s z) (k.high s)

theorem accrual_from_entry (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 1)
    (ok : (ofBuild lean_farms).run s after) : SourceAccounts s c ∧ AccrualTail pid s after c := by
  obtain ⟨src,e,fresh,r,f,start,ret,regs,eff,prev,rate,tail⟩ := window_from_entry hm ld tag ok
  obtain ⟨k,z,u,val,w,h⟩ := book_accrual ret (split_emission r ret regs eff prev rate tail)
  have full := (classify_success s hm.laid ok).1
  have rg : InRegion (entry s 1) := (hm.laid.2 _ (Nat.le_of_lt (full 1 (by decide)).1)).1
  have fork := prepare_position k u w rg start.inputs h
  refine ⟨src,e,fresh,f,k,z,start,ret,val,?_⟩
  cases fresh
  · obtain ⟨v,g,back,frame,a,b,c,d,sp,_,run⟩ := fork
    have ag : InputAgrees s (prepared k s (k.memory s e false z) false) :=
      input_spill (booked_inputs k start.inputs) _ _ (by cases k <;> decide)
    obtain ⟨u,b',c',stake,ml,buf,mh,old,stack,rest⟩ := settle_load v rg ag a b c (runI_halts run)
    obtain ⟨bound,rest⟩ := high_mark_guard k ret back rest
    exact ⟨u,g,back,frame.1,frame.2.1,frame.2.2.1,frame.2.2.2.1,frame.2.2.2.2,b',c',stake,ml,buf.trans d,mh,old,stack.trans sp,mh ▸ c' ▸ bound,halts_run rest⟩
  · exact fork

def PreservesAccrualTail : Prop :=
  ∀ {pid c c' s after}, Inv pid c → Machine s pid → (ofBuild lean_farms).on s →
    Loads c s → Stores c s after c' → Lamports c s after c' → (∀ i < 8, Full s i) →
    s.mem (dataPtr s) = FarmOp.stake.tag → dataLen s = FarmOp.stake.length →
    OldOrFresh .stake c s pid → VaultAccounts .stake c s → SourceAccounts s c → AccrualTail pid s after c → Inv pid c'

theorem p4_after_accrual (pres : PreservesAccrualTail) : P4 (ofBuild lean_farms) adapter := by
  apply p4_from_stake_entry
  intro pid c c' s after inv hm on ld st lam tag ok
  obtain ⟨full,op,wire,len,_,_,_,abi,tail⟩ := classify_success s hm.laid ok
  rw [tag] at wire
  cases op with
  | openFarm | claim | exit => contradiction
  | stake =>
    obtain ⟨hdr,vault,_⟩ := checked_accounts hm ld full len abi tail
    obtain ⟨src,work⟩ := accrual_from_entry hm ld tag ok
    exact pres inv hm on ld st lam full tag len hdr (vault (by decide)) src work

end FarmAudit.Guard.Staking
