import FarmAudit.StakeEmission
import FarmAudit.StakeFractionHelper
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser
attribute [local simp] step Src.get alu64 jumpTaken load store Spec.set

abbrev fractionResult (s e : SvmState) (fresh : Bool) (z : UInt64) :=
  Fraction.fractionEnv 0x200001ff8 s (emitted s e fresh) z

theorem fraction_pass (r : Nat → UInt64) (w : WindowRegs s r) (nz : farmTotal s ≠ 0)
    (ok : Finishes ⟨r,1310,[f],emitted s e fresh⟩ after) :
    ∃ z u, z.toNat = fractionNat s ∧ WindowRegs s u ∧ u 0 = 0 ∧
      Finishes ⟨u,1322,[f],fractionResult s e fresh z⟩ after := by
  have tot : (emitted s e fresh).readU64 0x200001f38 = farmTotal s :=
    (r64_w64_far (by unfold Far; decide : Far 0x200001f38 8 0x200001f28 8)).trans (stack_total s e fresh)
  have em : (emitted s e fresh).readU64 0x200001f28 = emissionWord s := Kit.readU64_writeU64_same ..
  have sp := w.stack
  obtain ⟨_,run⟩ := ok
  have h := runI_halts run
  iterate 11 (rw [halts_iff] at h; simp [sp,tot,em,nz] at h)
  obtain ⟨z,hz,u,rc,a,b,c,d,t,tail⟩ := Fraction.fraction_return (s := s) _ (by rfl) rfl rfl rfl rfl rfl nz h
  exact ⟨z,u,hz,⟨a.trans w.farm,b.trans w.position,c.trans w.user,d.trans w.amount,t⟩,rc,halts_run tail⟩

theorem fraction_read (s e : SvmState) (fresh : Bool) (z : UInt64) :
    (fractionResult s e fresh z).readU64 0x200001ff8 = z := by
  unfold fractionResult Fraction.fractionEnv
  split <;> exact Kit.readU64_writeU64_same ..

theorem fraction_away (s e : SvmState) (fresh : Bool) (z a : UInt64)
    (h0 : Far a 8 0x200001ff8 8) (h1 : Far a 8 0x200002ff8 8) :
    (fractionResult s e fresh z).readU64 a = (emitted s e fresh).readU64 a := by
  unfold fractionResult Fraction.fractionEnv
  split
  · exact r64_w64_far h0
  · exact (r64_w64_far h0).trans (r64_w64_far h1)

end FarmAudit.Guard.Staking
