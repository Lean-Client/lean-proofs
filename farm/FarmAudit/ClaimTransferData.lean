import FarmAudit.PayPacket921
import FarmAudit.PayPacket994
import FarmAudit.PayPacket1055
import FarmAudit.PayPacket1119
namespace FarmAudit.Guard.Pay
open LeanSVM Spec Spec.Built FarmSafety Parser

/-- Account writes and the subsequent trace that constructs the transfer payload. -/
def ClaimData (s after : SvmState) (reward : Nat) : Prop :=
  ∃ (r : Nat → UInt64) (pc : Nat) (g : Frame) (e : SvmState) (slot lo hi total : UInt64),
    let base := booked s e slot lo hi total
    pc ∈ [921,994,1055,1119] ∧ g.ret = 147 ∧ (r 3).toNat = reward ∧
    total.toNat = (paid s).toNat + reward ∧ slot.toNat = bookedSlot s ∧
    limbValue lo hi = sourceAccumulator s ∧ InputAgrees s e ∧ e.cpiHandler = s.cpiHandler ∧
    Payload ⟨s,base,r 3⟩ after ⟨r,pc,[g],base⟩

theorem claim_transfer_data (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 2)
    (ok : (ofBuild lean_farms).run s after) : ClaimData s after (owed s) := by
  obtain ⟨r,pc,g,e,slot,lo,hi,total,mem,gr,sp,farm,_,pay,tot,ts,value,wire,ag,handler,h⟩ :=
    booked_from_entry hm ld tag ok
  obtain ⟨full,_⟩ := classify_success s hm.laid ok
  have fr := (hm.laid.2 _ (Nat.le_of_lt (full 0 (by decide)).1)).1
  have pr := (hm.laid.2 _ (Nat.le_of_lt (full 1 (by decide)).1)).1
  have w := wire_booked (slot := slot) (lo := lo) (hi := hi) (total := total) fr pr wire
  have stack : [g].map Frame.ret = [147] := congrArg (fun n => [n]) gr
  refine ⟨r,pc,g,e,slot,lo,hi,total,mem,gr,pay,tot,ts,value,ag,handler,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact packet921 ⟨s,booked s e slot lo hi total,r 3⟩ w r [g] stack rfl farm sp h
  · exact packet994 ⟨s,booked s e slot lo hi total,r 3⟩ w r [g] stack rfl farm sp h
  · exact packet1055 ⟨s,booked s e slot lo hi total,r 3⟩ w r [g] stack rfl farm sp h
  · exact packet1119 ⟨s,booked s e slot lo hi total,r 3⟩ w r [g] stack rfl farm sp h
end FarmAudit.Guard.Pay
