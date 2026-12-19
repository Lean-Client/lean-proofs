import FarmAudit.OpenProbePrepare
import FarmAudit.OpenProbeSeeds
import FarmAudit.OpenProbeCpiReturn
namespace FarmAudit.Guard.Opening.Probe
open LeanSVM Spec Spec.Built FarmSafety Parser

abbrev packet (s e : SvmState) : Tx := ⟨s,(Funding.packet s e).afterCpi⟩

structure Visit (x : Tx) (after : SvmState) : Prop where
  response : x.response.1 = 0
  invoke : sysInvokeSignedC 0x200002ea8 0x200002f10 4 0x200001fa8 1 x.cpiState = .ok 0 after
  returned : x.afterCpi = after
  handler : x.cpiState.cpiHandler = x.initial.cpiHandler

private theorem image_handler (base : SvmState) (ws : List StackWrite) :
    (image base ws).cpiHandler = base.cpiHandler := by
  induction ws with
  | nil => rfl
  | cons w tail ih => cases w <;> exact ih

private theorem first_handler (x : Funding.Tx) : x.afterCpi.cpiHandler = x.cpiState.cpiHandler := by
  unfold Funding.Tx.afterCpi
  by_cases z : x.response.1 = 0
  · simp only [z,ite_true]
  · simp only [z,ite_false]

set_option maxRecDepth 4096 in
theorem visit (hm : Machine s pid) (full : ∀ i < 8, Full s i) (v : FundedAt s e after f r) :
    Visit (packet s e) after := by
  let x := packet s e
  have region : Region x := ⟨fun i hi => (hm.laid.2 _ (Nat.le_of_lt (full i hi).1)).1⟩
  obtain ⟨u,p0,args⟩ := prepare (f := f) r v.stack v.farm v.reward (from_funding hm full v)
  obtain ⟨u1,g1,p1,stk,reg1⟩ := traceEnterTransfer x region u [f] args (by simp [v.ret])
  obtain ⟨u2,g2,_,p2,stk,reg2⟩ := finish_packet x region u1 g1 reg1 stk
  have c0 := finish_tail (after := after) p0 v.continued
  have c1 := finish_tail (after := after) p1 c0
  have c2 := finish_tail (after := after) p2 c1
  obtain ⟨_,h⟩ := c2
  obtain ⟨ok,ret,inv⟩ := invoke_success x u2 g2 reg2 stk (runI_halts h)
  refine ⟨ok,inv,ret,?_⟩
  let first := Funding.packet s e
  exact (image_handler _ (writesInvokeFrame x)).trans ((first_handler first).trans
    ((image_handler _ (Funding.writesInvokeFrame first)).trans ((image_handler _ (recordWrites s)).trans
    ((image_handler _ (clockWrites _)).trans ((image_handler e (scheduleWrites s)).trans v.handler)))))

end FarmAudit.Guard.Opening.Probe
