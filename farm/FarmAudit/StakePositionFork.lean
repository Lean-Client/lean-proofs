import FarmAudit.StakeBookedMemory
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser
attribute [local simp] step Src.get alu64 jumpTaken load store Spec.set

def previousAmount (s : SvmState) (fresh : Bool) : UInt64 := if fresh then 0 else amount s
abbrev prepared (k : Route) (s base : SvmState) (fresh : Bool) :=
  base.writeU64 k.amountAddr (previousAmount s fresh)

def PositionFork (k : Route) (s base after : SvmState) (fresh : Bool) (f : Frame) (lo hi : UInt64) : Prop :=
  if fresh then
    ∃ u, WindowRegs s u ∧ Finishes ⟨u,k.joinPC,[f],(prepared k s base true).writeU64 k.dueAddr 0⟩ after
  else
    ∃ u g, g.ret = k.returnPC ∧ (g.r6 = entry s 0 ∧ g.r7 = entry s 1 ∧ g.r8 = entry s 2 ∧ g.r9 = s.readU64 (dataPtr s+1) ∧ g.r10 = 0x200002000) ∧
      u 1 = entry s 1+88 ∧ u 2 = lo ∧ u 3 = hi ∧ u 4 = 0x200001ff8 ∧ u 10 = 0x200003000 ∧
      Finishes ⟨u,707,[g,f],prepared k s base false⟩ after

private theorem fresh_path_stale (r : Nat → UInt64) (w : WindowRegs s r)
    (flag : base.readU64 0x200001f70 = 1) (tail : Finishes ⟨r,Route.stale.pc,[f],base⟩ after) :
    PositionFork .stale s base after true f lo hi := by
  have sp := w.stack
  have pos := w.position
  have flag' : (base.writeU64 Route.stale.amountAddr 0).readU64 0x200001f70 = 1 :=
    (r64_w64_far (by unfold Far; decide)).trans flag
  obtain ⟨_,run⟩ := tail
  have h := runI_halts run
  simp only [Route.pc] at h
  simp only [Route.amountAddr] at flag'
  iterate 10 (rw [halts_iff] at h; simp [sp,pos,flag,flag'] at h)
  refine ⟨_,?_,halts_run h⟩
  exact ⟨w.farm,w.position,w.user,w.amount,w.stack⟩


private theorem fresh_path_empty (r : Nat → UInt64) (w : WindowRegs s r)
    (flag : base.readU64 0x200001f70 = 1) (tail : Finishes ⟨r,Route.empty.pc,[f],base⟩ after) :
    PositionFork .empty s base after true f lo hi := by
  have sp := w.stack
  have pos := w.position
  have flag' : (base.writeU64 Route.empty.amountAddr 0).readU64 0x200001f70 = 1 :=
    (r64_w64_far (by unfold Far; decide)).trans flag
  obtain ⟨_,run⟩ := tail
  have h := runI_halts run
  simp only [Route.pc] at h
  simp only [Route.amountAddr] at flag'
  iterate 10 (rw [halts_iff] at h; simp [sp,pos,flag,flag'] at h)
  refine ⟨_,?_,halts_run h⟩
  exact ⟨w.farm,w.position,w.user,w.amount,w.stack⟩


private theorem fresh_path_simple (r : Nat → UInt64) (w : WindowRegs s r)
    (flag : base.readU64 0x200001f70 = 1) (tail : Finishes ⟨r,Route.simple.pc,[f],base⟩ after) :
    PositionFork .simple s base after true f lo hi := by
  have sp := w.stack
  have pos := w.position
  have flag' : (base.writeU64 Route.simple.amountAddr 0).readU64 0x200001f70 = 1 :=
    (r64_w64_far (by unfold Far; decide)).trans flag
  obtain ⟨_,run⟩ := tail
  have h := runI_halts run
  simp only [Route.pc] at h
  simp only [Route.amountAddr] at flag'
  iterate 10 (rw [halts_iff] at h; simp [sp,pos,flag,flag'] at h)
  refine ⟨_,?_,halts_run h⟩
  exact ⟨w.farm,w.position,w.user,w.amount,w.stack⟩


private theorem fresh_path_carry (r : Nat → UInt64) (w : WindowRegs s r)
    (flag : base.readU64 0x200001f70 = 1) (tail : Finishes ⟨r,Route.carry.pc,[f],base⟩ after) :
    PositionFork .carry s base after true f lo hi := by
  have sp := w.stack
  have pos := w.position
  have flag' : (base.writeU64 Route.carry.amountAddr 0).readU64 0x200001f70 = 1 :=
    (r64_w64_far (by unfold Far; decide)).trans flag
  obtain ⟨_,run⟩ := tail
  have h := runI_halts run
  simp only [Route.pc] at h
  simp only [Route.amountAddr] at flag'
  iterate 10 (rw [halts_iff] at h; simp [sp,pos,flag,flag'] at h)
  refine ⟨_,?_,halts_run h⟩
  exact ⟨w.farm,w.position,w.user,w.amount,w.stack⟩


private theorem fresh_path (k : Route) (r : Nat → UInt64) (w : WindowRegs s r)
    (flag : base.readU64 0x200001f70 = 1) (tail : Finishes ⟨r,k.pc,[f],base⟩ after) :
    PositionFork k s base after true f lo hi := by
  cases k with
  | stale => exact fresh_path_stale r w flag tail
  | empty => exact fresh_path_empty r w flag tail
  | simple => exact fresh_path_simple r w flag tail
  | carry => exact fresh_path_carry r w flag tail

private theorem existing_path_stale (r : Nat → UInt64) (w : WindowRegs s r)
    (flag : base.readU64 0x200001f70 = 0) (old : base.readU64 (entry s 1+160) = amount s)
    (lo : base.readU64 Route.stale.lowAddr = l) (hi : base.readU64 Route.stale.highAddr = hWord)
    (tail : Finishes ⟨r,Route.stale.pc,[f],base⟩ after) : PositionFork .stale s base after false f l hWord := by
  let v := base.writeU64 Route.stale.amountAddr (amount s)
  have flag' : v.readU64 0x200001f70 = 0 := (r64_w64_far (by unfold Far; decide)).trans flag
  have low : v.readU64 Route.stale.lowAddr = l := (r64_w64_far (by unfold Far; decide)).trans lo
  have high : v.readU64 Route.stale.highAddr = hWord := (r64_w64_far (by unfold Far; decide)).trans hi
  have sp := w.stack
  have pos := w.position
  obtain ⟨_,run⟩ := tail
  have h := runI_halts run
  simp only [Route.pc] at h
  simp only [v,Route.lowAddr,Route.highAddr,Route.amountAddr] at flag' low high
  iterate 13 (rw [halts_iff] at h; simp [sp,pos,flag,old,flag',low,high] at h)
  refine ⟨_,_,rfl,?_,rfl,rfl,rfl,rfl,rfl,halts_run h⟩
  exact ⟨w.farm,rfl,w.user,w.amount,rfl⟩


private theorem existing_path_empty (r : Nat → UInt64) (w : WindowRegs s r)
    (flag : base.readU64 0x200001f70 = 0) (old : base.readU64 (entry s 1+160) = amount s)
    (lo : base.readU64 Route.empty.lowAddr = l) (hi : base.readU64 Route.empty.highAddr = hWord)
    (tail : Finishes ⟨r,Route.empty.pc,[f],base⟩ after) : PositionFork .empty s base after false f l hWord := by
  let v := base.writeU64 Route.empty.amountAddr (amount s)
  have flag' : v.readU64 0x200001f70 = 0 := (r64_w64_far (by unfold Far; decide)).trans flag
  have low : v.readU64 Route.empty.lowAddr = l := (r64_w64_far (by unfold Far; decide)).trans lo
  have high : v.readU64 Route.empty.highAddr = hWord := (r64_w64_far (by unfold Far; decide)).trans hi
  have sp := w.stack
  have pos := w.position
  obtain ⟨_,run⟩ := tail
  have h := runI_halts run
  simp only [Route.pc] at h
  simp only [v,Route.lowAddr,Route.highAddr,Route.amountAddr] at flag' low high
  iterate 13 (rw [halts_iff] at h; simp [sp,pos,flag,old,flag',low,high] at h)
  refine ⟨_,_,rfl,?_,rfl,rfl,rfl,rfl,rfl,halts_run h⟩
  exact ⟨w.farm,rfl,w.user,w.amount,rfl⟩


private theorem existing_path_simple (r : Nat → UInt64) (w : WindowRegs s r)
    (flag : base.readU64 0x200001f70 = 0) (old : base.readU64 (entry s 1+160) = amount s)
    (lo : base.readU64 Route.simple.lowAddr = l) (hi : base.readU64 Route.simple.highAddr = hWord)
    (tail : Finishes ⟨r,Route.simple.pc,[f],base⟩ after) : PositionFork .simple s base after false f l hWord := by
  let v := base.writeU64 Route.simple.amountAddr (amount s)
  have flag' : v.readU64 0x200001f70 = 0 := (r64_w64_far (by unfold Far; decide)).trans flag
  have low : v.readU64 Route.simple.lowAddr = l := (r64_w64_far (by unfold Far; decide)).trans lo
  have high : v.readU64 Route.simple.highAddr = hWord := (r64_w64_far (by unfold Far; decide)).trans hi
  have sp := w.stack
  have pos := w.position
  obtain ⟨_,run⟩ := tail
  have h := runI_halts run
  simp only [Route.pc] at h
  simp only [v,Route.lowAddr,Route.highAddr,Route.amountAddr] at flag' low high
  iterate 13 (rw [halts_iff] at h; simp [sp,pos,flag,old,flag',low,high] at h)
  refine ⟨_,_,rfl,?_,rfl,rfl,rfl,rfl,rfl,halts_run h⟩
  exact ⟨w.farm,rfl,w.user,w.amount,rfl⟩


private theorem existing_path_carry (r : Nat → UInt64) (w : WindowRegs s r)
    (flag : base.readU64 0x200001f70 = 0) (old : base.readU64 (entry s 1+160) = amount s)
    (lo : base.readU64 Route.carry.lowAddr = l) (hi : base.readU64 Route.carry.highAddr = hWord)
    (tail : Finishes ⟨r,Route.carry.pc,[f],base⟩ after) : PositionFork .carry s base after false f l hWord := by
  let v := base.writeU64 Route.carry.amountAddr (amount s)
  have flag' : v.readU64 0x200001f70 = 0 := (r64_w64_far (by unfold Far; decide)).trans flag
  have low : v.readU64 Route.carry.lowAddr = l := (r64_w64_far (by unfold Far; decide)).trans lo
  have high : v.readU64 Route.carry.highAddr = hWord := (r64_w64_far (by unfold Far; decide)).trans hi
  have sp := w.stack
  have pos := w.position
  obtain ⟨_,run⟩ := tail
  have h := runI_halts run
  simp only [Route.pc] at h
  simp only [v,Route.lowAddr,Route.highAddr,Route.amountAddr] at flag' low high
  iterate 13 (rw [halts_iff] at h; simp [sp,pos,flag,old,flag',low,high] at h)
  refine ⟨_,_,rfl,?_,rfl,rfl,rfl,rfl,rfl,halts_run h⟩
  exact ⟨w.farm,rfl,w.user,w.amount,rfl⟩


private theorem existing_path (k : Route) (r : Nat → UInt64) (w : WindowRegs s r)
    (flag : base.readU64 0x200001f70 = 0) (old : base.readU64 (entry s 1+160) = amount s)
    (lo : base.readU64 k.lowAddr = l) (hi : base.readU64 k.highAddr = hWord)
    (tail : Finishes ⟨r,k.pc,[f],base⟩ after) : PositionFork k s base after false f l hWord := by
  cases k with
  | stale => exact existing_path_stale r w flag old lo hi tail
  | empty => exact existing_path_empty r w flag old lo hi tail
  | simple => exact existing_path_simple r w flag old lo hi tail
  | carry => exact existing_path_carry r w flag old lo hi tail

theorem prepare_position (k : Route) (r : Nat → UInt64) (w : WindowRegs s r) (rg : InRegion (entry s 1))
    (ag : InputAgrees s e) (tail : Finishes ⟨r,k.pc,[f],k.memory s e fresh z⟩ after) :
    PositionFork k s (k.memory s e fresh z) after fresh f (k.low s z) (k.high s) := by
  obtain ⟨flag,lo,hi⟩ := booked_words k s e fresh z
  have old : (k.memory s e fresh z).readU64 (entry s 1+160) = amount s := by
    apply Kit.readU64_congr
    intro j hj
    rw [UInt64.add_assoc]
    apply input_flag (booked_inputs k ag) rg
    have small := UInt64.lt_iff_toNat_lt.mp hj
    change j.toNat < 8 at small
    simp only [UInt64.toNat_add,UInt64.reduceToNat]; omega
  cases fresh
  · exact existing_path k r w flag old lo hi tail
  · exact fresh_path k r w flag tail

end FarmAudit.Guard.Staking
