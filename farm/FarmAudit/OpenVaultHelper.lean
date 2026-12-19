import FarmAudit.OpenVaultLayout
namespace FarmAudit.Guard.Opening
open LeanSVM Spec Spec.Built Spec.Farm FarmSafety Parser
attribute [local simp] step Src.get alu64 jumpTaken load Spec.set

private theorem cmp1709 : KeyCallAt lean_farms.insns 1709 209 := by simp [KeyCallAt,KeyFnAt]

private theorem vault_owner (room : (f::fs).length+1 < 64) (zero : ZeroReturn f.ret fs e after)
    (cur : VaultCursor e after f fs 1705 v a) :
    Kit.key e (a+8) = Kit.key e (v+120) ∧ VaultCursor e after f fs 1714 v a := by
  obtain ⟨r,six,seven,h⟩ := cur
  iterate 4 (rw [halts_iff] at h; simp [*] at h)
  obtain ⟨u,rc,us,up,_,_,_,h⟩ := keyfn_call cmp1709 _ _ _ room h
  simp [*] at rc us up
  by_cases key : keyEqB e (a+8) (v+120) = true
  · simp [*] at rc
    iterate 2 (rw [halts_iff] at h; simp [*] at h)
    refine ⟨keys_of_flag key,_,?_,?_,h⟩ <;> assumption
  · simp [*] at rc
    iterate 4 (rw [halts_iff] at h; simp [*] at h)
    exact (reject_layout zero h (by simp)).elim

private theorem field1714 (zero : ZeroReturn f.ret fs e after) (cur : VaultCursor e after f fs 1714 v a) :
    e.readU32 (v+160) = 0 ∧ VaultCursor e after f fs 1718 v a := by
  obtain ⟨r,six,seven,h⟩ := cur
  by_cases ok : e.readU32 (v+160) = 0
  · iterate 2 (rw [halts_iff] at h; simp [*] at h)
    refine ⟨ok,_,?_,?_,h⟩ <;> assumption
  · have wide : (e.readU32 (v+160)).toUInt64 ≠ 0 := fun h => ok (by simpa using congrArg UInt64.toUInt32 h)
    iterate 4 (rw [halts_iff] at h; simp [*] at h)
    exact (reject_layout zero h (by simp)).elim

private theorem field1718 (zero : ZeroReturn f.ret fs e after) (cur : VaultCursor e after f fs 1718 v a) :
    e.readU8 (v+196) = 1 ∧ VaultCursor e after f fs 1722 v a := by
  obtain ⟨r,six,seven,h⟩ := cur
  by_cases ok : e.readU8 (v+196) = 1
  · iterate 2 (rw [halts_iff] at h; simp [*] at h)
    refine ⟨ok,_,?_,?_,h⟩ <;> assumption
  · iterate 4 (rw [halts_iff] at h; simp [*] at h)
    exact (reject_layout zero h (by simp)).elim

private theorem field1722 (zero : ZeroReturn f.ret fs e after) (cur : VaultCursor e after f fs 1722 v a) :
    e.readU32 (v+197) = 0 ∧ VaultCursor e after f fs 1726 v a := by
  obtain ⟨r,six,seven,h⟩ := cur
  by_cases ok : e.readU32 (v+197) = 0
  · iterate 2 (rw [halts_iff] at h; simp [*] at h)
    refine ⟨ok,_,?_,?_,h⟩ <;> assumption
  · have wide : (e.readU32 (v+197)).toUInt64 ≠ 0 := fun h => ok (by simpa using congrArg UInt64.toUInt32 h)
    iterate 4 (rw [halts_iff] at h; simp [*] at h)
    exact (reject_layout zero h (by simp)).elim

private theorem field1726 (zero : ZeroReturn f.ret fs e after) (cur : VaultCursor e after f fs 1726 v a) :
    e.readU32 (v+217) = 0 ∧ VaultCursor e after f fs 1730 v a := by
  obtain ⟨r,six,seven,h⟩ := cur
  by_cases ok : e.readU32 (v+217) = 0
  · iterate 2 (rw [halts_iff] at h; simp [*] at h)
    refine ⟨ok,_,?_,?_,h⟩ <;> assumption
  · have wide : (e.readU32 (v+217)).toUInt64 ≠ 0 := fun h => ok (by simpa using congrArg UInt64.toUInt32 h)
    iterate 4 (rw [halts_iff] at h; simp [*] at h)
    exact (reject_layout zero h (by simp)).elim

theorem vault_helper (r : Nat → UInt64) (room : (f::fs).length+1 < 64)
    (zero : ZeroReturn f.ret fs e after)
    (h : Halts lean_farms.insns ⟨r,1684,f::fs,e⟩ (.exit 0 after)) :
    LeanFarms.VaultOk e (r 1) (r 2) ∧ Returned f fs e (.exit 0 after) (· = 0) := by
  obtain ⟨program,cur⟩ := vault_program r room zero h
  obtain ⟨layout,cur⟩ := vault_layout zero cur
  obtain ⟨owner,cur⟩ := vault_owner room zero cur
  obtain ⟨delegate,cur⟩ := field1714 zero cur
  obtain ⟨state,cur⟩ := field1718 zero cur
  obtain ⟨native,cur⟩ := field1722 zero cur
  obtain ⟨close,cur⟩ := field1726 zero cur
  obtain ⟨u,_,_,tail⟩ := cur
  iterate 2 (rw [halts_iff] at tail; simp at tail)
  refine ⟨⟨program,layout,owner,delegate,state,native,close⟩,_,?_,?_,tail⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · rfl

end FarmAudit.Guard.Opening
