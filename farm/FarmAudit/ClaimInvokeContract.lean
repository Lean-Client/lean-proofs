import FarmAudit.InvocationStart921
import FarmAudit.InvocationStart994
import FarmAudit.InvocationStart1055
import FarmAudit.InvocationStart1119
import FarmAudit.ClaimCpiSeeds
import FarmAudit.ClaimCpiReturn
namespace FarmAudit.Guard.Pay.Invoke
open LeanSVM Spec Spec.Built FarmSafety Parser

def Route.startPC : Route → Nat
  | .at921 => 921
  | .at994 => 994
  | .at1055 => 1055
  | .at1119 => 1119

structure Visit (x : Tx) (after : SvmState) : Prop where
  trace : ∃ (m : Mach) (u : Nat → UInt64) (fs : List Frame) (n : Nat),
    m.pc = x.route.startPC ∧ m.env = x.base ∧ Run n m ⟨u,495,fs,x.cpiState⟩ ∧
    fs.map Frame.ret = [x.route.ret,147] ∧ RegsInvokeFrame x u
  response : x.response.1 = 0
  post : x.afterCpi = after
  invoke : sysInvokeSignedC 0x200002ea8 0x200002f10 4 x.route.signers 1 x.cpiState = .ok 0 after
  handler : x.cpiState.cpiHandler = x.base.cpiHandler

theorem finish_visit (x : Tx) (rg : Region x) (start : Mach) (pc : start.pc = x.route.startPC) (base : start.env = x.base)
    (r : Nat → UInt64) (fs : List Frame)
    (first : Run n start ⟨r,442,fs,image x.base (writesEnterTransfer x)⟩)
    (stack : fs.map Frame.ret = [x.route.ret,147]) (regs : RegsEnterTransfer x r)
    (h : Halts lean_farms.insns ⟨r,442,fs,image x.base (writesEnterTransfer x)⟩ (.exit 0 after)) : Visit x after := by
  obtain ⟨u,gs,k,path,returns,cpi⟩ := finish_packet x rg r fs regs stack
  obtain ⟨ok,post,invoke⟩ := invoke_success x u gs cpi returns (residual path h)
  have whole := run_append first path
  have hh : x.cpiState.cpiHandler = start.env.cpiHandler := @run_keeps_handler _ start ⟨u,495,gs,x.cpiState⟩ whole
  exact ⟨⟨start,u,gs,_,pc,base,whole,returns,cpi⟩,ok,post,invoke,by simpa only [base] using hh⟩

def FromEntry (s after : SvmState) : Prop :=
  ∃ (e : SvmState) (slot lo hi total amt : UInt64) (k : Route),
    let x : Tx := ⟨s,booked s e slot lo hi total,amt,k⟩
    amt.toNat = owed s ∧ total.toNat = (paid s).toNat + owed s ∧ slot.toNat = bookedSlot s ∧
    limbValue lo hi = sourceAccumulator s ∧ InputAgrees s e ∧ e.cpiHandler = s.cpiHandler ∧ Visit x after

theorem invocation_from_entry (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 2)
    (ok : (ofBuild lean_farms).run s after) : FromEntry s after := by
  obtain ⟨r,pc,g,e,slot,lo,hi,total,mem,gr,sp,farm,_,pay,tot,ts,value,wire,ag,handler,h⟩ :=
    booked_from_entry hm ld tag ok
  obtain ⟨full,_⟩ := classify_success s hm.laid ok
  have rg (i : Nat) (hi : i < 8) := (hm.laid.2 _ (Nat.le_of_lt (full i hi).1)).1
  have w := wire_booked (slot := slot) (lo := lo) (hi := hi) (total := total) (rg 0 (by decide)) (rg 1 (by decide)) wire
  have stack : [g].map Frame.ret = [147] := congrArg (fun n => [n]) gr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · let x : Tx := ⟨s,booked s e slot lo hi total,r 3,.at921⟩
    obtain ⟨u,gs,⟨_,first⟩,st,regs,tail⟩ := start921 x rfl w r [g] stack rfl farm sp h
    exact ⟨e,slot,lo,hi,total,r 3,.at921,pay,tot,ts,value,ag,handler,finish_visit x ⟨rg⟩ _ rfl rfl u gs first st regs tail⟩
  · let x : Tx := ⟨s,booked s e slot lo hi total,r 3,.at994⟩
    obtain ⟨u,gs,⟨_,first⟩,st,regs,tail⟩ := start994 x rfl w r [g] stack rfl farm sp h
    exact ⟨e,slot,lo,hi,total,r 3,.at994,pay,tot,ts,value,ag,handler,finish_visit x ⟨rg⟩ _ rfl rfl u gs first st regs tail⟩
  · let x : Tx := ⟨s,booked s e slot lo hi total,r 3,.at1055⟩
    obtain ⟨u,gs,⟨_,first⟩,st,regs,tail⟩ := start1055 x rfl w r [g] stack rfl farm sp h
    exact ⟨e,slot,lo,hi,total,r 3,.at1055,pay,tot,ts,value,ag,handler,finish_visit x ⟨rg⟩ _ rfl rfl u gs first st regs tail⟩
  · let x : Tx := ⟨s,booked s e slot lo hi total,r 3,.at1119⟩
    obtain ⟨u,gs,⟨_,first⟩,st,regs,tail⟩ := start1119 x rfl w r [g] stack rfl farm sp h
    exact ⟨e,slot,lo,hi,total,r 3,.at1119,pay,tot,ts,value,ag,handler,finish_visit x ⟨rg⟩ _ rfl rfl u gs first st regs tail⟩
end FarmAudit.Guard.Pay.Invoke
