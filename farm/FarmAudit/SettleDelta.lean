import FarmAudit.SettleBorrow
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser

def deltaLo (lo mark : UInt64) : UInt64 :=
  if mark ≤ lo then lo - mark else 0xffffffffffffffff - (mark - lo)

theorem settle_whole (r : Nat → UInt64) (callers : CallerStack fs)
    (h : Halts lean_farms.insns ⟨r,725,fs,e⟩ (.exit 0 after)) :
    ∃ u, u 7 = r 4 * (r 3 - r 1) ∧
      (u 7).toNat = (r 4).toNat * (r 3 - r 1).toNat ∧
      u 2 = r 2 ∧ u 4 = r 4 ∧ u 5 = r 5 ∧ u 6 = r 6 ∧ u 8 = r 8 ∧ u 10 = r 10 ∧
      Halts lean_farms.insns ⟨u,741,fs,e⟩ (.exit 0 after) := by
  by_cases zero : r 4 = 0
  · iterate 2 (rw [halts_iff] at h; simp [step,jumpTaken,Src.get,alu64,zero] at h)
    refine ⟨_,?_,?_,?_,?_,?_,?_,?_,?_,h⟩
    · simp [Spec.set,zero]
    · simp [Spec.set,zero]
    all_goals rfl
  · iterate 8 (rw [halts_iff] at h; simp [step,jumpTaken,Src.get,alu64,Spec.set,zero] at h)
    by_cases check : r 4 * (r 3 - r 1) / r 4 = r 3 - r 1
    · iterate 3 (rw [halts_iff] at h; simp [step,jumpTaken,Src.get,alu64,Spec.set,check] at h)
      refine ⟨_,?_,?_,?_,?_,?_,?_,?_,?_,h⟩
      · rfl
      · exact exact_product _ _ check
      all_goals rfl
    · rw [halts_iff] at h; simp [step,jumpTaken,Src.get,Spec.set,check] at h
      exact False.elim (no_error_block 735 lean_farms_735 lean_farms_737 callers _ h)

private theorem from750 (r : Nat → UInt64) (sp : r 10 = 0x200003000) (callers : CallerStack fs)
    (h : Halts lean_farms.insns ⟨r,750,fs,e⟩ o) :
    ∃ u f, f.ret = 757 ∧ f.r6 = r 6 ∧ f.r7 = r 7 ∧ f.r8 = r 8 ∧ f.r10 = r 10 ∧
      u 1 = r 4 ∧ u 2 = r 2 ∧ u 3 = 0xffffffffffffffff ∧
      u 4 = 0x200002ff8 ∧ u 10 = 0x200004000 ∧ Halts lean_farms.insns ⟨u,667,f::fs,e⟩ o := by
  obtain ⟨f,g,rfl,_⟩ := callers
  iterate 7 (rw [halts_iff] at h; simp [step,Src.get,alu64,Spec.set,sp] at h)
  refine ⟨_,_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,h⟩
  all_goals first | rfl | exact sp.symm

theorem settle_fraction_args (r : Nat → UInt64) (sp : r 10 = 0x200003000) (callers : CallerStack fs)
    (h : Halts lean_farms.insns ⟨r,741,fs,e⟩ o) :
    ∃ u f, f.ret = 757 ∧ f.r6 = r 6 ∧ f.r7 = r 7 ∧ f.r8 = r 8 ∧ f.r10 = r 10 ∧
      u 1 = r 4 ∧ u 2 = deltaLo (r 2) (r 5) ∧ u 3 = 0xffffffffffffffff ∧
      u 4 = 0x200002ff8 ∧ u 10 = 0x200004000 ∧ Halts lean_farms.insns ⟨u,667,f::fs,e⟩ o := by
  by_cases le : r 5 ≤ r 2
  · iterate 2 (rw [halts_iff] at h; simp [step,Src.get,jumpTaken,alu64,le] at h)
    simp only [deltaLo,le,ite_true]
    exact from750 (Spec.set r 2 (r 2 - r 5)) sp callers h
  · iterate 8 (rw [halts_iff] at h; simp [step,Src.get,jumpTaken,alu64,Spec.set,le] at h)
    obtain ⟨u,f,rt,six,seven,eight,ten,a,b,c,d,sp',tail⟩ := from750 _ (by assumption) callers h
    exact ⟨u,f,rt,six,seven,eight,ten,a,by simpa [deltaLo,le,Spec.set] using b,c,d,sp',tail⟩

/-- Value of the high and low differences, including a borrow at scale 2^64−1. -/
theorem delta_value (lo hi ml mh : UInt64) (hw : mh ≤ hi) (hb : borrow lo ml ≤ hi-mh) :
    ((hi-mh) - borrow lo ml).toNat * LeanFarms.accS + (deltaLo lo ml).toNat =
      limbValue lo hi - limbValue ml mh := by
  rw [UInt64.toNat_sub_of_le _ _ hb,UInt64.toNat_sub_of_le _ _ hw]
  have h := UInt64.le_iff_toNat_le.mp hw
  have q := UInt64.le_iff_toNat_le.mp hb
  rw [UInt64.toNat_sub_of_le _ _ hw] at q
  unfold limbValue
  rw [LeanFarms.accS_eq]
  have lbound := lo.toNat_lt
  have mbound := ml.toNat_lt
  by_cases le : ml ≤ lo
  · simp only [borrow,deltaLo,le,ite_true,UInt64.toNat_sub_of_le _ _ le]
    have ll := UInt64.le_iff_toNat_le.mp le
    change (_ - _ - 0) * _ + _ = _
    omega
  · have lt := Nat.lt_of_not_ge (fun h => le (UInt64.le_iff_toNat_le.mpr h))
    have rev := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt lt)
    have bound : ml-lo ≤ (0xffffffffffffffff : UInt64) := UInt64.le_iff_toNat_le.mpr (by
      change _ ≤ 18446744073709551615; have := (ml-lo).toNat_lt; omega)
    simp only [borrow,deltaLo,le,ite_false,UInt64.toNat_sub_of_le _ _ bound,UInt64.toNat_sub_of_le _ _ rev]
    simp only [borrow,le,ite_false] at q
    change 1 ≤ hi.toNat - mh.toNat at q
    change (_ - _ - 1) * _ + (18446744073709551615 - _) = _
    omega
end FarmAudit.Guard
