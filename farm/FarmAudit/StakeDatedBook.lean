import FarmAudit.StakeTransferVectorRead
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser
def DatedBook (s e after : SvmState) (fresh : Bool) (f : Frame) : Prop :=
  ∃ k : Route, ∃ z r, (k.last s).toNat = Pay.bookedSlot s ∧ limbValue (k.low s z) (k.high s) = sourceAccumulator s ∧ WindowRegs s r ∧
    Finishes ⟨r,k.pc,[f],k.memory s e fresh z⟩ after
private theorem active_last (h : ¬ effectiveSlot s ≤ farmLast s) : (effectiveSlot s).toNat = Pay.bookedSlot s :=
  (Nat.max_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge (fun le => h (UInt64.le_iff_toNat_le.mpr le))))).symm
attribute [local simp] step Src.get alu64 jumpTaken load store Spec.set

private theorem finish_dated_active (r : Nat → UInt64) (ret : f.ret = 168) (w : WindowRegs s r)
    (a : r 0 = room s) (b : r 5 = z) (active : ¬ effectiveSlot s ≤ farmLast s)
    (nz : farmTotal s ≠ 0) (ex : ExactEmission s) (hz : z.toNat = fractionNat s)
    (sum : (highWord s).toNat = (oldHi s).toNat + (whole s).toNat)
    (h : Halts lean_farms.insns ⟨r,1344,[f],combined s e fresh z⟩ (.exit 0 after)) : DatedBook s e after fresh f := by
  have sp := w.stack
  have target := active_value active nz ex
  have low := (pre_sum_word s e fresh z 0x200001f48 (by unfold Far; decide) (by unfold Far; decide)
    (by unfold Far; decide) (by unfold Far; decide) (by unfold Far; decide)).trans (image_word _ _ (savedWrites s) (v := oldLo s) rfl)
  have lo : (combined s e fresh z).readU64 0x200001f48 = oldLo s :=
    (r64_w64_far (by unfold Far; decide : Far 0x200001f48 8 0x200001f28 8)).trans
    ((r64_w64_far (by unfold Far; decide : Far 0x200001f48 8 0x200001f38 8)).trans low)
  have hi : (combined s e fresh z).readU64 0x200001f38 = highWord s :=
    (r64_w64_far (by unfold Far; decide : Far 0x200001f38 8 0x200001f28 8)).trans (Kit.readU64_writeU64_same ..)
  by_cases take : room s ≤ z
  · let t := (combined s e fresh z).writeU64 0x200001f18 (highWord s + 1)
    have hi' : t.readU64 0x200001f38 = highWord s := (r64_w64_far (by unfold Far; decide)).trans hi
    have inc : t.readU64 0x200001f18 = highWord s + 1 := Kit.readU64_writeU64_same ..
    have room' : t.readU64 0x200001f28 = room s := (r64_w64_far (by unfold Far; decide)).trans (Kit.readU64_writeU64_same ..)
    have z' : t.readU64 0x200001f20 = z := by
      unfold t combined savedHigh
      iterate 3 rw [r64_w64_far (by unfold Far; decide)]
      exact Kit.readU64_writeU64_same ..
    iterate 4 (rw [halts_iff] at h; simp [a,b,take,sp,hi] at h)
    change Halts _ ⟨_,1431,[f],t⟩ _ at h
    iterate 2 (rw [halts_iff] at h; simp [sp,hi',inc] at h)
    obtain ⟨bound,tail⟩ := checked_add 1433 lean_farms_1433 _ ret h
    have exactInc := add_guard_exact (highWord s) 1 bound
    change Halts _ ⟨_,1434,[f],t⟩ _ at tail
    iterate 4 (rw [halts_iff] at tail; simp [sp,z',room'] at tail)
    refine ⟨.carry,z,_,active_last active,(carry_value hz sum exactInc take).trans target.symm,?_,halts_run tail⟩
    exact ⟨w.farm,w.position,w.user,w.amount,w.stack⟩
  · iterate 4 (rw [halts_iff] at h; simp [a,b,take,sp,lo] at h)
    refine ⟨.simple,z,_,active_last active,(simple_value hz sum take).trans target.symm,?_,halts_run h⟩
    exact ⟨w.farm,w.position,w.user,w.amount,w.stack⟩

theorem book_dated (ret : f.ret = 168) (route : EmissionRoute s e after fresh f) : DatedBook s e after fresh f := by
  cases route with
  | stale le w tail => exact ⟨.stale,0,_,(Nat.max_eq_left (UInt64.le_iff_toNat_le.mp le)).symm,(inactive_value (Or.inl le)).symm,w,tail⟩
  | empty active zero w tail => exact ⟨.empty,0,_,active_last active,(inactive_value (Or.inr zero)).symm,w,tail⟩
  | accrued active nz ex w tail =>
    obtain ⟨z,r,hz,w,rc,_,run⟩ := fraction_pass _ w nz tail
    obtain ⟨u,w,q,h⟩ := quotient r w rc nz (runI_halts run)
    obtain ⟨sum,v,w,room_,z',h⟩ := combine u w ret q h
    exact finish_dated_active v ret w room_ z' active nz ex hz sum h

end FarmAudit.Guard.Staking
