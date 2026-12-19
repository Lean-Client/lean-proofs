import FarmAudit.StakeRecordFrame
import FarmAudit.StakeDatedEntry
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

structure Ledger where
  initial : SvmState
  base : SvmState
  route : Route
  fresh : Bool
  fraction : UInt64
  due : UInt64

abbrev Ledger.writes (x : Ledger) := transferWrites x.route x.initial (x.route.last x.initial)
    (x.route.low x.initial x.fraction) (x.route.high x.initial) (farmTotal x.initial + deposit x.initial)
    (previousAmount x.initial x.fresh + deposit x.initial) x.due
abbrev Ledger.tx (x : Ledger) : Token.Tx := ⟨x.initial,recordImage x.initial x.base x.writes,x.route⟩

structure Paid (pid : Key) (c : Chain) (after : SvmState) (x : Ledger) : Prop where
  inputs : InputAgrees x.initial x.base
  position : PositionAccount pid x.initial c x.fresh
  date : (x.route.last x.initial).toNat = Pay.bookedSlot x.initial
  acc : limbValue (x.route.low x.initial x.fraction) (x.route.high x.initial) = sourceAccumulator x.initial
  owed : x.due.toNat = (if x.fresh then 0 else Settle.originalDue x.initial)
  stake : (previousAmount x.initial x.fresh+deposit x.initial).toNat = (previousAmount x.initial x.fresh).toNat+(deposit x.initial).toNat
  total : (farmTotal x.initial+deposit x.initial).toNat = (farmTotal x.initial).toNat+(deposit x.initial).toNat
  handler : x.tx.cpiState.cpiHandler = x.initial.cpiHandler
  response : x.tx.response.1 = 0
  effect : Token.PaidTransfer x.tx after

theorem paid_from_entry (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 1)
    (ok : (ofBuild lean_farms).run s after) : ∃ base k fresh z due, Paid pid c after ⟨s,base,k,fresh,z,due⟩ := by
  obtain ⟨src,e,fresh,f,k,z,start,ret,date,val,work⟩ := dated_from_entry hm ld tag ok
  have full := (classify_success s hm.laid ok).1
  obtain ⟨due,v,slow,r,owed,w,_,run⟩ := join_position k ret val work
  obtain ⟨old,tot⟩ := settlement_balances k s e fresh slow z v due
  obtain ⟨u,regs,a2,a3,xa,xt,_,run'⟩ := check_deposits k r ret w old tot (runI_halts run)
  obtain ⟨prev,low,high,pay⟩ := settled_fields k s e fresh slow z v due
  obtain ⟨u',regs',stake,tail⟩ := commit_farm k u regs a2 a3 prev low high (runI_halts run')
  obtain ⟨ag,cd⟩ := settled_caller k start slow z v due
  let base := settled k s e fresh slow z v due
  let x : Ledger := ⟨s,base,k,fresh,z,due⟩
  have ready : Ready k s base after f (k.last s) (k.low s z) (k.high s)
      (farmTotal s+deposit s) (previousAmount s fresh+deposit s) due := by
    cases k
    · exact vector_stale hm full ag cd u' regs' stake low high pay tail
    · exact vector_empty hm full ag cd u' regs' stake low high pay tail
    · exact vector_simple hm full ag cd u' regs' stake low high pay tail
    · exact vector_carry hm full ag cd u' regs' stake low high pay tail
  obtain ⟨q,g,gr,q1,q2,q3,q4,q5,q10,suffix⟩ := enter_transfer k ready
  obtain ⟨src',mint,dst,user⟩ := transfer_accounts hm full k base (k.last s) (k.low s z) (k.high s)
    (farmTotal s+deposit s) (previousAmount s fresh+deposit s) due
  obtain ⟨u,tr,regs⟩ := Token.traceEnterTransfer x.tx q [g,f] ⟨q1,q2,q3,q4,q5,q10⟩ ⟨src',mint,dst,user⟩
  have stack : [g,f].map Frame.ret = [x.tx.route.callPC+1,168] := by change [g.ret,f.ret] = [k.callPC+1,168]; rw [gr,ret]
  obtain ⟨q,gs,n,path,frame,_,args⟩ := Token.finish_packet x.tx ⟨fun i h => (hm.laid.2 _ (Nat.le_of_lt (full i h).1)).1⟩ u [g,f] regs stack
  have rest := finish_tail path (finish_tail tr suffix)
  have hh := (shared_runtime ok rest).handler
  obtain ⟨_,run⟩ := rest
  obtain ⟨resp,_,invoke⟩ := Token.invoke_success x.tx q gs args frame (runI_halts run)
  have effect := Token.paid_transfer x.tx hm ld full (transfer_suffix hm full ag k) hh resp invoke src.token src.mint
  exact ⟨base,k,fresh,z,due,ag,start.position,date,val,owed,a2 ▸ xa,a3 ▸ xt,hh,resp,effect⟩

end FarmAudit.Guard.Staking
