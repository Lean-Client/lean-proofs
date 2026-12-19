import FarmAudit.ClaimAuthorityKeys
import FarmAudit.ClaimMoveIdentity
import FarmAudit.ClaimAccountFrame
namespace FarmAudit.Guard.Pay.Invoke
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

private theorem scheduled_last (s : SvmState) : bookedSlot s = (accrued s (entry s 0) s.slot.toNat).1 := by
  unfold bookedSlot accrued
  rw [effective_nat]
  exact (accrueSpec_last ..).symm

/-- Every successful tag-2 run of the pinned farm ELF refines the standard chain Claim transition. -/
theorem elf_claim_step (hm : Machine s pid) (hload : Loads c s) (tag : s.mem (dataPtr s) = 2)
    (ok : (ofBuild lean_farms).run s after) (hstore : Stores c s after c') :
    ClaimStep pid (Signed s) s.slot c c' (keyAt s (entry s 0)) (keyAt s (entry s 1))
      (keyAt s (entry s 2)) (keyAt s (entry s 3)) (keyAt s (entry s 4)) (keyAt s (entry s 6)) := by
  obtain ⟨hF,_⟩ := classify_success s hm.laid ok
  have hl := hm.laid
  have hsp : (0x400000000 : UInt64).toNat ≤ 0x400000000 := by decide
  have hf := claim_frame hm hload tag ok
  simp only [ledgerRanges,List.cons_append,List.nil_append] at hf
  have F0 := hF 0 (by decide); have F1 := hF 1 (by decide)
  have F3 := hF 3 (by decide); have F4 := hF 4 (by decide)
  obtain ⟨hfarm,vault,tokLen⟩ := claim_reward_vault hm hload tag ok
  obtain ⟨hp,pf,po,sign,_⟩ := signed_position_from_entry hm hload (Or.inl tag) ok
  have hpos : IsPosRec pid c (keyAt s (entry s 1)) := ⟨hp.1,hp.2.1,hp.2.2.1⟩
  obtain ⟨f',p',rest⟩ := account_changes hm hload tag ok hstore
  have lf : (s.readU64 (entry s 0 + 80)).toNat = 152 := by rw [← ld_len hload F0, hfarm.2.1]; rfl
  have lf' : (after.readU64 (entry s 0 + 80)).toNat = 152 := by rw [← st_len hstore F0, f'.2.1, hfarm.2.1]; rfl
  have lp : (s.readU64 (entry s 1 + 80)).toNat = 104 := by rw [← ld_len hload F1, hpos.2.1]; rfl
  have lp' : (after.readU64 (entry s 1 + 80)).toNat = 104 := by rw [← st_len hstore F1, p'.2.1, hpos.2.1]; rfl
  have rf' : ∀ o : UInt64, o.toNat + 8 ≤ 152 →
      (c' (keyAt s (entry s 0))).u64 o = after.readU64 (entry s 0 + (88 + o)) := fun o ho => by
    rw [st_u64 hstore F0 o (by rw [lf']; exact ho), UInt64.add_assoc]
  have rp' : ∀ o : UInt64, o.toNat + 8 ≤ 104 →
      (c' (keyAt s (entry s 1))).u64 o = after.readU64 (entry s 1 + (88 + o)) := fun o ho => by
    rw [st_u64 hstore F1 o (by rw [lp']; exact ho), UInt64.add_assoc]
  have hs := sched_eq hload F0 lf s.slot
  have ho := owed_eq hload F0 F1 lf lp s.slot

  obtain ⟨slot,lo,hi,total,⟨rLast,rLo,rHi,rPaid,pLo,pHi,z⟩,last,acc,paidSum⟩ := records_from_entry hm hload tag ok
  have pd : (c (keyAt s (entry s 0))).u64 144 = paid s := by
    rw [ld_u64 hload F0 144 (by rw [lf]; decide),UInt64.add_assoc]; rfl
  obtain ⟨amt,amtEq,move⟩ := moved_from_entry hm hload tag ok
  refine ⟨hfarm,hpos,pf,po,sign,vault,⟨key_ne hm F0 F1 (by decide),key_ne hm F0 F3 (by decide),
    key_ne hm F0 F4 (by decide),key_ne hm F1 F3 (by decide),key_ne hm F1 F4 (by decide)⟩,
    tokLen,f',?_,?_,(sched_carry _ _).symm,?_,p',?_,?_,?_,?_,rest⟩
  · rw [rf' 112 (by decide),hs]; exact (congrArg UInt64.toNat rLast).trans (last.trans (scheduled_last s))
  · unfold accN; rw [rf' 120 (by decide),rf' 128 (by decide),hs]
    change (after.readU64 (entry s 0+216)).toNat * accS + (after.readU64 (entry s 0+208)).toNat = _
    rw [rLo,rHi]; exact acc
  · rw [rf' 144 (by decide),pd,ho]; exact (congrArg UInt64.toNat rPaid).trans paidSum
  · unfold markN; rw [rp' 80 (by decide),rp' 88 (by decide),hs]
    change (after.readU64 (entry s 1+176)).toNat * accS + (after.readU64 (entry s 1+168)).toNat = _
    rw [pLo,pHi]; exact acc
  · rw [rp' 96 (by decide)]; exact z
  · rw [ho]; change TokMove _ _ _ _ _ (owed s); rw [← amtEq]
    exact tokMove_of_moved hm hsp hf hload hstore F4 F3 (hF 6 (by decide)) (by decide) move (by hw_tac) (by hw_tac)
  · intro unsigned
    rw [ld_u8 hload F0 8 (by rw [lf]; decide),UInt64.add_assoc]
    exact authority_from_entry hm hload tag ok unsigned

end FarmAudit.Guard.Pay.Invoke
