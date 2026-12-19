import FarmAudit.PayLedger
namespace FarmAudit.Guard.Pay
open LeanSVM Spec Spec.Built FarmSafety Parser
set_option maxHeartbeats 800000
theorem ledger903 (r : Nat → UInt64) (gr : g.ret=147) (z : r 0=0)
    (pay : (e.readU64 (settleOutput 903)).toNat = owed s)
    (c : Caller s 903 lo hi (saved r 903) e) (value : limbValue lo hi = sourceAccumulator s)
    (ag : InputAgrees s e) (handler : e.cpiHandler=s.cpiHandler)
    (fr : InRegion (entry s 0)) (pr : InRegion (entry s 1))
    (h : Halts lean_farms.insns ⟨r,903,[g],e⟩ (.exit 0 after)) : BookedVisit s after := by
  have sp : r 10 = 0x200002000 := c.sp
  have farm : r 6 = entry s 0 := c.farm
  have pos : r 7 = entry s 1 := c.pos
  have prior : r 8 = paid s := c.prior
  let p := e.readU64 0x200001f60
  change p.toNat = _ at pay
  have low : e.readU64 0x200001e88 = lo := c.loEq
  have high : e.readU64 0x200001ea8 = hi := c.hiEq
  let slot := e.readU64 0x200001ea0
  have ts : slot.toNat = bookedSlot s := c.last
  iterate 5 (rw [halts_iff] at h; simp [step,Src.get,jumpTaken,alu64,load,Spec.set,z,sp,prior] at h)
  obtain ⟨guard,tail⟩ := take_checked 908 lean_farms_908 _ gr h
  change r 8 ≤ paid s + p at guard
  rw [prior] at guard
  have exactTotal := add_guard_exact (paid s) p guard
  rw [pay] at exactTotal
  iterate 12 (rw [halts_iff] at tail; simp (disch := first | assumption | decide) [step,Src.get,load,store,Spec.set,sp,farm,pos,low,high,stack_read_after_account] at tail)
  refine ⟨_,921,g,e,slot,lo,hi,paid s + p,by decide,gr,?_,?_,?_,?_,exactTotal,ts,value,c.wire,ag,handler,tail⟩
  all_goals first | exact sp | exact farm | exact pos | exact pay

theorem ledger976 (r : Nat → UInt64) (gr : g.ret=147) (z : r 0=0)
    (pay : (e.readU64 (settleOutput 976)).toNat = owed s)
    (c : Caller s 976 lo hi (saved r 976) e) (value : limbValue lo hi = sourceAccumulator s)
    (ag : InputAgrees s e) (handler : e.cpiHandler=s.cpiHandler)
    (fr : InRegion (entry s 0)) (pr : InRegion (entry s 1))
    (h : Halts lean_farms.insns ⟨r,976,[g],e⟩ (.exit 0 after)) : BookedVisit s after := by
  have sp : r 10 = 0x200002000 := c.sp
  have farm : r 6 = entry s 0 := c.farm
  have pos : r 7 = entry s 1 := c.pos
  have prior : r 8 = paid s := c.prior
  let p := e.readU64 0x200001f60
  change p.toNat = _ at pay
  have low : e.readU64 0x200001e90 = lo := c.loEq
  have high : e.readU64 0x200001e88 = hi := c.hiEq
  let slot := e.readU64 0x200001ea0
  have ts : slot.toNat = bookedSlot s := c.last
  iterate 5 (rw [halts_iff] at h; simp [step,Src.get,jumpTaken,alu64,load,Spec.set,z,sp,prior] at h)
  obtain ⟨guard,tail⟩ := take_checked 981 lean_farms_981 _ gr h
  change r 8 ≤ paid s + p at guard
  rw [prior] at guard
  have exactTotal := add_guard_exact (paid s) p guard
  rw [pay] at exactTotal
  iterate 12 (rw [halts_iff] at tail; simp (disch := first | assumption | decide) [step,Src.get,load,store,Spec.set,sp,farm,pos,low,high,stack_read_after_account] at tail)
  refine ⟨_,994,g,e,slot,lo,hi,paid s + p,by decide,gr,?_,?_,?_,?_,exactTotal,ts,value,c.wire,ag,handler,tail⟩
  all_goals first | exact sp | exact farm | exact pos | exact pay

theorem ledger1039 (r : Nat → UInt64) (gr : g.ret=147) (z : r 0=0)
    (pay : (e.readU64 (settleOutput 1039)).toNat = owed s)
    (c : Caller s 1039 lo hi (saved r 1039) e) (value : limbValue lo hi = sourceAccumulator s)
    (ag : InputAgrees s e) (handler : e.cpiHandler=s.cpiHandler)
    (fr : InRegion (entry s 0)) (pr : InRegion (entry s 1))
    (h : Halts lean_farms.insns ⟨r,1039,[g],e⟩ (.exit 0 after)) : BookedVisit s after := by
  have sp : r 10 = 0x200002000 := c.sp
  have farm : r 6 = entry s 0 := c.farm
  have pos : r 7 = entry s 1 := c.pos
  have prior : r 8 = paid s := c.prior
  let p := e.readU64 0x200001fd0
  change p.toNat = _ at pay
  have low : r 9 = lo := c.loEq
  have high : e.readU64 0x200001eb0 = hi := c.hiEq
  let slot := e.readU64 0x200001ea0
  have ts : slot.toNat = bookedSlot s := c.last
  iterate 5 (rw [halts_iff] at h; simp [step,Src.get,jumpTaken,alu64,load,Spec.set,z,sp,prior] at h)
  obtain ⟨guard,tail⟩ := take_checked 1044 lean_farms_1044 _ gr h
  change r 8 ≤ paid s + p at guard
  rw [prior] at guard
  have exactTotal := add_guard_exact (paid s) p guard
  rw [pay] at exactTotal
  iterate 10 (rw [halts_iff] at tail; simp (disch := first | assumption | decide) [step,Src.get,load,store,Spec.set,sp,farm,pos,low,high,stack_read_after_account] at tail)
  refine ⟨_,1055,g,e,slot,lo,hi,paid s + p,by decide,gr,?_,?_,?_,?_,exactTotal,ts,value,c.wire,ag,handler,tail⟩
  all_goals first | exact sp | exact farm | exact pos | exact pay

theorem ledger1100 (r : Nat → UInt64) (gr : g.ret=147) (z : r 0=0)
    (pay : (e.readU64 (settleOutput 1100)).toNat = owed s)
    (c : Caller s 1100 lo hi (saved r 1100) e) (value : limbValue lo hi = sourceAccumulator s)
    (ag : InputAgrees s e) (handler : e.cpiHandler=s.cpiHandler)
    (fr : InRegion (entry s 0)) (pr : InRegion (entry s 1))
    (h : Halts lean_farms.insns ⟨r,1100,[g],e⟩ (.exit 0 after)) : BookedVisit s after := by
  have sp : r 10 = 0x200002000 := c.sp
  have farm : r 6 = entry s 0 := c.farm
  have pos : r 7 = entry s 1 := c.pos
  have prior : r 8 = paid s := c.prior
  let p := e.readU64 0x200001fd0
  change p.toNat = _ at pay
  have low : r 9 = lo := c.loEq
  have high : e.readU64 0x200001eb0 = hi := c.hiEq
  let slot := e.readU64 0x200001ec0
  have ts : slot.toNat = bookedSlot s := c.last
  iterate 5 (rw [halts_iff] at h; simp [step,Src.get,jumpTaken,alu64,load,Spec.set,z,sp,prior] at h)
  obtain ⟨guard,tail⟩ := take1105 _ gr h
  change r 8 ≤ paid s + p at guard
  rw [prior] at guard
  have exactTotal := add_guard_exact (paid s) p guard
  rw [pay] at exactTotal
  iterate 10 (rw [halts_iff] at tail; simp (disch := first | assumption | decide) [step,Src.get,load,store,Spec.set,sp,farm,pos,low,high,stack_read_after_account] at tail)
  refine ⟨_,1119,g,e,slot,lo,hi,paid s + p,by decide,gr,?_,?_,?_,?_,exactTotal,ts,value,c.wire,ag,handler,tail⟩
  all_goals first | exact sp | exact farm | exact pos | exact pay

theorem booked_from_entry (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 2)
    (ok : (ofBuild lean_farms).run s after) : BookedVisit s after := by
  obtain ⟨r,pc,g,e,lo,hi,member,gr,z,pay,caller,value,ag,handler,h⟩ := returned_from_entry hm ld tag ok
  obtain ⟨full,_⟩ := classify_success s hm.laid ok
  have fr := (hm.laid.2 _ (Nat.le_of_lt (full 0 (by decide)).1)).1
  have pr := (hm.laid.2 _ (Nat.le_of_lt (full 1 (by decide)).1)).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl
  · exact ledger903 r gr z pay caller value ag handler fr pr h
  · exact ledger976 r gr z pay caller value ag handler fr pr h
  · exact ledger1039 r gr z pay caller value ag handler fr pr h
  · exact ledger1100 r gr z pay caller value ag handler fr pr h
end FarmAudit.Guard.Pay
