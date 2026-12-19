import FarmAudit.StakeWindowContract
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser
attribute [local simp] step Src.get alu64 jumpTaken load store Spec.set

abbrev emitted (s e : SvmState) (fresh : Bool) :=
  (withWindow s e fresh).writeU64 0x200001f28 (emissionWord s)

theorem stack_total (s e : SvmState) (fresh : Bool) :
    (withWindow s e fresh).readU64 0x200001f38 = farmTotal s :=
  (r64_w64_far (by unfold Far; decide : Far 0x200001f38 8 0x200001f30 8)).trans (image_word _ _ (savedWrites s) rfl)

theorem overflow_fails (ret : f.ret = 168)
    (h : Halts lean_farms.insns ⟨r,1674,[f],e⟩ (.exit 0 after)) : False := by
  iterate 3 (rw [halts_iff] at h; simp [*] at h)

abbrev ExactEmission (s : SvmState) := (emissionWord s).toNat =
  (farmRate s).toNat * ((effectiveSlot s).toNat - (farmLast s).toNat)

theorem active_emission (r : Nat → UInt64) (w : WindowRegs s r) (ret : f.ret = 168)
    (active : ¬ effectiveSlot s ≤ farmLast s) (prev : r 5 = farmLast s) (rate : r 2 = farmRate s)
    (ok : Finishes ⟨r,1295,[f],withWindow s e fresh⟩ after) : ExactEmission s ∧
    ∃ u, WindowRegs s u ∧ Finishes ⟨u,1310,[f],emitted s e fresh⟩ after := by
  obtain ⟨_,run⟩ := ok
  have h := runI_halts run
  have sp := w.stack
  have eff : (withWindow s e fresh).readU64 0x200001f30 = effectiveSlot s := Kit.readU64_writeU64_same ..
  by_cases zero : farmRate s = 0
  · iterate 2 (rw [halts_iff] at h; simp [rate,zero,sp] at h)
    have em : emissionWord s = 0 := by simp [emissionWord,zero]

    exact ⟨by simp [ExactEmission,em,zero],_,w,by simpa only [Finishes,emitted,em] using halts_run h⟩
  · iterate 10 (rw [halts_iff] at h; simp [rate,zero,sp,eff,prev] at h)
    by_cases safe : emissionWord s / farmRate s = elapsedWord s
    case neg =>
      have bad : (farmRate s * (effectiveSlot s - farmLast s)) / farmRate s ≠ effectiveSlot s - farmLast s := safe
      rw [halts_iff] at h; simp [bad] at h
      exact (overflow_fails ret h).elim
    have good : (farmRate s * (effectiveSlot s - farmLast s)) / farmRate s = effectiveSlot s - farmLast s := safe
    iterate 3 (rw [halts_iff] at h; simp [good,sp] at h)
    have ex := exact_product _ _ safe
    have later : (farmLast s).toNat ≤ (effectiveSlot s).toNat := Nat.le_of_lt (Nat.lt_of_not_ge (fun ge => active (UInt64.le_iff_toNat_le.mpr ge)))
    have dt : (elapsedWord s).toNat = (effectiveSlot s).toNat - (farmLast s).toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr later)
    rw [dt] at ex
    refine ⟨ex,_,?_,halts_run h⟩
    exact ⟨w.farm,w.position,w.user,w.amount,w.stack⟩

inductive EmissionRoute (s e after : SvmState) (fresh : Bool) (f : Frame) : Prop where
  | stale (le : effectiveSlot s ≤ farmLast s) (w : WindowRegs s r)
      (tail : Finishes ⟨r,1598,[f],withWindow s e fresh⟩ after)
  | empty (active : ¬ effectiveSlot s ≤ farmLast s) (zero : farmTotal s = 0) (w : WindowRegs s r)
      (tail : Finishes ⟨r,1518,[f],withWindow s e fresh⟩ after)
  | accrued (active : ¬ effectiveSlot s ≤ farmLast s) (nz : farmTotal s ≠ 0) (ex : ExactEmission s)
      (w : WindowRegs s r) (tail : Finishes ⟨r,1310,[f],emitted s e fresh⟩ after)

theorem split_emission (r : Nat → UInt64) (ret : f.ret = 168) (w : WindowRegs s r)
    (eff : r 0 = effectiveSlot s) (prev : r 5 = farmLast s) (rate : r 2 = farmRate s)
    (ok : Finishes ⟨r,1292,[f],withWindow s e fresh⟩ after) : EmissionRoute s e after fresh f := by
  obtain ⟨_,run⟩ := ok
  have h := runI_halts run
  have sp := w.stack
  by_cases le : effectiveSlot s ≤ farmLast s
  · rw [halts_iff] at h; simp [eff,prev,le] at h
    exact .stale le w (halts_run h)
  · iterate 2 (rw [halts_iff] at h; simp [eff,prev,le,sp,stack_total] at h)
    by_cases empty : farmTotal s = 0
    · rw [halts_iff] at h; simp [empty] at h
      refine .empty le empty ?_ (halts_run h)
      exact ⟨w.farm,w.position,w.user,w.amount,w.stack⟩
    · rw [halts_iff] at h; simp [empty] at h
      obtain ⟨ex,u,wr,rest⟩ := active_emission _ (⟨w.farm,w.position,w.user,w.amount,w.stack⟩ : WindowRegs s (Spec.set r 0 (farmTotal s)))
        ret le prev rate (halts_run h)
      exact .accrued le empty ex wr rest

end FarmAudit.Guard.Staking
