import FarmAudit.TokenGuard
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser Spec.Farm
attribute [local simp] step Src.get alu64 jumpTaken load Spec.set

private theorem cmp354 : KeyCallAt lean_farms.insns 354 209 := by simp [KeyCallAt, KeyFnAt]
private theorem cmp370 : KeyCallAt lean_farms.insns 370 209 := by simp [KeyCallAt, KeyFnAt]
private theorem cmp379 : KeyCallAt lean_farms.insns 379 209 := by simp [KeyCallAt, KeyFnAt]

theorem keys_of_flag (eq : keyEqB e a b = true) : Kit.key e a = Kit.key e b := by
  simpa only [keyEqB,Bool.and_eq_true,beq_iff_eq,Kit.key,Prod.mk.injEq,and_assoc] using eq

private theorem pos_owner_signed (r : Nat → UInt64) (room : (f::fs).length+1 < 64)
    (zero : ZeroReturn f.ret fs e after) (h : Halts lean_farms.insns ⟨r,375,f::fs,e⟩ (.exit 0 after)) :
    Kit.key e (r 8+8) = Kit.key e (r 6+128) ∧ e.readU8 (r 8+1) ≠ 0 := by
  iterate 4 (rw [halts_iff] at h; simp at h)
  obtain ⟨u,rc,_,_,eight,_,_,h⟩ := keyfn_call cmp379 _ _ _ room h
  simp at rc eight
  by_cases eq : keyEqB e (r 8+8) (r 6+128) = true
  · simp [*] at rc
    refine ⟨keys_of_flag eq,fun bad => ?_⟩
    iterate 6 (rw [halts_iff] at h; simp [*] at h)
    have rc' := zero _ h
    simp at rc'
  · simp [*] at rc
    iterate 4 (rw [halts_iff] at h; simp [*] at h)
    have rc' := zero _ h
    simp at rc'

private theorem pos_links (r : Nat → UInt64) (room : (f::fs).length+1 < 64)
    (zero : ZeroReturn f.ret fs e after) (h : Halts lean_farms.insns ⟨r,366,f::fs,e⟩ (.exit 0 after)) :
    Kit.key e (r 7+8) = Kit.key e (r 6+96) ∧
    Kit.key e (r 8+8) = Kit.key e (r 6+128) ∧ e.readU8 (r 8+1) ≠ 0 := by
  iterate 4 (rw [halts_iff] at h; simp at h)
  obtain ⟨u,rc,six,_,eight,_,_,h⟩ := keyfn_call cmp370 _ _ _ room h
  simp at rc six eight
  by_cases eq : keyEqB e (r 7+8) (r 6+96) = true
  · simp [*] at rc
    iterate 2 (rw [halts_iff] at h; simp [*] at h)
    have links := pos_owner_signed _ room zero h
    exact ⟨keys_of_flag eq,by simpa [six,eight] using links⟩
  · simp [*] at rc
    iterate 6 (rw [halts_iff] at h; simp [*] at h)
    have bad := zero _ h; simp at bad

private theorem pos_fields (r : Nat → UInt64) (room : (f::fs).length+1 < 64)
    (zero : ZeroReturn f.ret fs e after) (h : Halts lean_farms.insns ⟨r,357,f::fs,e⟩ (.exit 0 after)) :
    e.readU64 (r 6+80) = 104 ∧ e.readU64 (r 6+88) = LeanFarms.posMagic ∧
    Kit.key e (r 7+8) = Kit.key e (r 6+96) ∧ Kit.key e (r 8+8) = Kit.key e (r 6+128) ∧
    e.readU8 (r 8+1) ≠ 0 := by
  by_cases len : e.readU64 (r 6+80) = 104
  · by_cases tag : e.readU64 (r 6+88) = 0x313030534f50464c
    · iterate 5 (rw [halts_iff] at h; simp [*] at h)
      have next := pos_links _ room zero h
      exact ⟨len,tag,next⟩
    · iterate 7 (rw [halts_iff] at h; simp [*] at h)
      have bad := zero _ h; simp at bad
  · iterate 6 (rw [halts_iff] at h; simp [*] at h)
    have bad := zero _ h; simp at bad

theorem position_of_success (r : Nat → UInt64) (room : (f::fs).length+1 < 64)
    (zero : ZeroReturn f.ret fs e after) (h : Halts lean_farms.insns ⟨r,343,f::fs,e⟩ (.exit 0 after)) :
    LeanFarms.PosOk e (r 1) (r 2) (r 3) (r 4) := by
  by_cases w : e.readU8 (r 1+2) = 0
  · iterate 9 (rw [halts_iff] at h; simp [*] at h)
    have bad := zero _ h; simp at bad
  · have nz : (e.readU8 (r 1+2)).toUInt64 ≠ 0 := fun z => w ((u8_toUInt64_eq _ 0 (by decide)).mp z)
    iterate 8 (rw [halts_iff] at h; simp [*] at h)
    obtain ⟨u,rc,six,seven,eight,_,_,h⟩ := keyfn_call cmp354 _ _ _ room h
    simp at rc six seven eight
    by_cases eq : keyEqB e (r 1+40) (r 4) = true
    · simp [*] at rc
      iterate 2 (rw [halts_iff] at h; simp [*] at h)
      obtain ⟨size,magic,links⟩ := pos_fields _ room zero h
      exact ⟨⟨w,keys_of_flag eq,by simpa [six] using size⟩,by simpa [six] using magic,
        by simpa [six,seven,eight] using links⟩
    · simp [*] at rc
      iterate 4 (rw [halts_iff] at h; simp [*] at h)
      have bad := zero _ h; simp at bad

theorem position_guard (r : Nat → UInt64) (room : (f::fs).length+1 < 64)
    (zero : ZeroReturn f.ret fs e after) (h : Halts lean_farms.insns ⟨r,343,f::fs,e⟩ (.exit 0 after)) :
    LeanFarms.PosOk e (r 1) (r 2) (r 3) (r 4) ∧ Returned f fs e (.exit 0 after) (· = 0) := by
  have fields := position_of_success r room zero h
  obtain ⟨_,v,trace,rc,keep⟩ := pos_return r f fs e room fields
  obtain ⟨_,rest⟩ := finish_tail trace (halts_run h)
  exact ⟨fields,v,keep,rc,runI_halts rest⟩
end FarmAudit.Guard
