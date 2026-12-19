import FarmAudit.PayActive
namespace FarmAudit.Guard.Pay
open LeanSVM Spec Spec.Built FarmSafety Parser

/-- State seen by the shared settle helper; return PC identifies the caller's continuation. -/
structure SettleVisit (s after : SvmState) (lo hi : UInt64) (ret : Nat) : Prop where
  visit : ∃ r f fs e, f.ret = ret ∧ fs.map Frame.ret = [147] ∧
    r 1 = entry s 1 + 88 ∧ r 2 = lo ∧ r 3 = hi ∧ r 4 = settleOutput ret ∧
    r 10 = 0x200003000 ∧ InputAgrees s e ∧ e.cpiHandler = s.cpiHandler ∧ Caller s ret lo hi f e ∧
    Halts lean_farms.insns ⟨r,707,f::fs,e⟩ (.exit 0 after)

private theorem input3 (ag : InputAgrees s e) : InputAgrees s (spilled s e z) :=
  input_spill (input_spill (input_spill ag _ _ (by decide)) _ _ (by decide)) _ _ (by decide)

theorem without_carry (r : Nat → UInt64) (farm : r 6 = entry s 0) (pd : r 8 = paid s) (wire : Wire s e)
    (time : (e.readU64 0x200001ea0).toNat = bookedSlot s) (sp : r 10 = 0x200002000) (pos : r 7 = entry s 1)
    (low : r 9 = oldLo s) (ret : fs.map Frame.ret = [147]) (ag : InputAgrees s e)
    (handler : e.cpiHandler = s.cpiHandler) (num : r 5 = z)
    (h : Halts lean_farms.insns ⟨r,893,fs,spilled s e z⟩ (.exit 0 after)) :
    SettleVisit s after (oldLo s + z) (highWord s) 903 := by
  let t := (spilled s e z).writeU64 0x200001e88 (oldLo s + z)
  have l : t.readU64 0x200001e88 = oldLo s + z := Kit.readU64_writeU64_same ..
  have w : t.readU64 0x200001ea8 = highWord s := by
    unfold t spilled
    iterate 2 rw [r64_w64_far (by unfold Far; decide)]
    exact Kit.readU64_writeU64_same ..
  dsimp only [t] at l w
  have depth := congrArg List.length ret
  simp at depth
  iterate 10 (rw [halts_iff] at h; simp [step,Src.get,alu64,Spec.set,load,store,sp,pos,low,num,l,w,depth] at h)
  have saved : Caller s 903 (oldLo s + z) (highWord s) ⟨r 6,entry s 1,r 8,oldLo s,0x200002000,903⟩ t := by
    refine ⟨rfl,farm,rfl,pd,?_,?_,?_,?_⟩
    · unfold t spilled
      iterate 4 apply Wire.write _ (by intro i; cases i <;> unfold Far <;> decide)
      exact wire
    · change t.readU64 0x200001e88 = _
      exact Kit.readU64_writeU64_same ..
    · change t.readU64 0x200001ea8 = _
      unfold t spilled
      iterate 2 rw [r64_w64_far (by unfold Far; decide)]
      exact Kit.readU64_writeU64_same ..
    · change (t.readU64 0x200001ea0).toNat = _
      unfold t spilled
      iterate 4 rw [r64_w64_far (by unfold Far; decide)]
      exact time
  refine ⟨_,_,_,t,rfl,ret,rfl,rfl,rfl,rfl,rfl,?_,handler,saved,h⟩
  exact input_spill (input3 ag) _ _ (by decide)

theorem with_carry (r : Nat → UInt64) (farm : r 6 = entry s 0) (pd : r 8 = paid s) (wire : Wire s e)
    (time : (e.readU64 0x200001ea0).toNat = bookedSlot s) (sp : r 10 = 0x200002000) (pos : r 7 = entry s 1)
    (ret : fs.map Frame.ret = [147]) (ag : InputAgrees s e) (handler : e.cpiHandler = s.cpiHandler)
    (h : Halts lean_farms.insns ⟨r,959,fs,spilled s e z⟩ (.exit 0 after)) :
    (highWord s + 1).toNat = (highWord s).toNat + 1 ∧
    SettleVisit s after (z - room s) (highWord s + 1) 976 := by
  let b := spilled s e z
  let c := b.writeU64 0x200001e88 (highWord s + 1)
  let d := c.writeU64 0x200001e90 (z - room s)
  have bh : b.readU64 0x200001ea8 = highWord s := by
    unfold b spilled; rw [r64_w64_far (by unfold Far; decide)]; exact Kit.readU64_writeU64_same ..
  have ch : c.readU64 0x200001ea8 = highWord s := (r64_w64_far (by unfold Far; decide)).trans bh
  have inc : c.readU64 0x200001e88 = highWord s + 1 := Kit.readU64_writeU64_same ..
  have cz : c.readU64 0x200001e90 = z := by
    unfold c b spilled; iterate 3 rw [r64_w64_far (by unfold Far; decide)]
    exact Kit.readU64_writeU64_same ..
  have cr : c.readU64 0x200001e98 = room s := by
    unfold c; rw [r64_w64_far (by unfold Far; decide)]; exact Kit.readU64_writeU64_same ..
  have dl : d.readU64 0x200001e90 = z - room s := Kit.readU64_writeU64_same ..
  have dh : d.readU64 0x200001e88 = highWord s + 1 := (r64_w64_far (by unfold Far; decide)).trans inc
  dsimp only [d,c,b] at bh ch inc cz cr dl dh
  iterate 5 (rw [halts_iff] at h; simp [step,Src.get,alu64,Spec.set,load,store,sp,bh,ch,inc] at h)
  obtain ⟨guard,tail⟩ := checked_jump 964 lean_farms_964 _ ret h
  have ex := add_guard_exact (highWord s) 1 guard
  have depth := congrArg List.length ret
  simp at depth
  iterate 11 (rw [halts_iff] at tail; simp [step,Src.get,alu64,Spec.set,load,store,sp,pos,cz,cr,dl,dh,depth] at tail)
  have saved : Caller s 976 (z - room s) (highWord s + 1) ⟨r 6,entry s 1,r 8,r 9,0x200002000,976⟩ d := by
    refine ⟨rfl,farm,rfl,pd,?_,?_,?_,?_⟩
    · unfold d c b spilled
      iterate 5 apply Wire.write _ (by intro i; cases i <;> unfold Far <;> decide)
      exact wire
    · change d.readU64 0x200001e90 = _
      exact Kit.readU64_writeU64_same ..
    · change d.readU64 0x200001e88 = _
      unfold d c b spilled
      iterate 1 rw [r64_w64_far (by unfold Far; decide)]
      exact Kit.readU64_writeU64_same ..
    · change (d.readU64 0x200001ea0).toNat = _
      unfold d c b spilled
      iterate 5 rw [r64_w64_far (by unfold Far; decide)]
      exact time
  refine ⟨ex,⟨_,_,_,d,rfl,ret,rfl,rfl,rfl,rfl,rfl,?_,handler,saved,tail⟩⟩
  exact input_spill (input_spill (input3 ag) _ _ (by decide)) _ _ (by decide)
end FarmAudit.Guard.Pay
