import FarmAudit.FarmGuardConsumer
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser
attribute [local simp] step Src.get alu64 jumpTaken load Spec.set

def Returned (f : Frame) (fs : List Frame) (e : SvmState) (o : Out) (P : UInt64 → Prop) : Prop :=
  ∃ v, Restored f v ∧ P (v 0) ∧ Halts lean_farms.insns ⟨v,f.ret,fs,e⟩ o

def TokenId (e : SvmState) (p : UInt64) :=
  Kit.key e p = Kit.tokenProgramKey ∨ Kit.key e p = token2022Key

private theorem extended (h : Halts lean_farms.insns ⟨r,281,f::fs,e⟩ o) :
    Returned f fs e o (fun v => v ≠ 0 → (r 2,r 3,r 4,r 1) = token2022Key) := by
  by_cases a : r 2 = 0xde8f75eee1f6dd06
  · by_cases b : r 3 = 0xdacd6ce4bc5d4218
    · by_cases c : r 4 = 0x270db9834dfc1ab6
      · by_cases d : r 1 = 0xfc8ba1d828f9bdfe
        · iterate 10 (rw [halts_iff] at h; simp [*] at h)
          exact ⟨_,⟨rfl,rfl,rfl,rfl,rfl⟩,fun _ => by rw [a,b,c,d]; rfl,h⟩
        · iterate 12 (rw [halts_iff] at h; simp [*] at h)
          exact ⟨_,⟨rfl,rfl,rfl,rfl,rfl⟩,fun nz => (nz rfl).elim,h⟩
      · iterate 10 (rw [halts_iff] at h; simp [*] at h)
        exact ⟨_,⟨rfl,rfl,rfl,rfl,rfl⟩,fun nz => (nz rfl).elim,h⟩
    · iterate 8 (rw [halts_iff] at h; simp [*] at h)
      exact ⟨_,⟨rfl,rfl,rfl,rfl,rfl⟩,fun nz => (nz rfl).elim,h⟩
  · iterate 6 (rw [halts_iff] at h; simp [*] at h)
    exact ⟨_,⟨rfl,rfl,rfl,rfl,rfl⟩,fun nz => (nz rfl).elim,h⟩

theorem token_id_of_return (h : Halts lean_farms.insns ⟨r,265,f::fs,e⟩ o) :
    Returned f fs e o (fun v => v ≠ 0 → TokenId e (r 1)) := by
  have fallback (u : Nat → UInt64) (k : (u 2,u 3,u 4,u 1) = Kit.key e (r 1))
      (tail : Halts lean_farms.insns ⟨u,281,f::fs,e⟩ o) :
      Returned f fs e o (fun v => v ≠ 0 → TokenId e (r 1)) := by
    obtain ⟨v,keep,val,rest⟩ := extended tail
    exact ⟨v,keep,fun nz => Or.inr (k.symm.trans (val nz)),rest⟩
  by_cases a : e.readU64 (r 1) = 0x93a165d7e1f6dd06
  · by_cases b : e.readU64 (r 1+8) = 0xac79ebce46e1cbd9
    · by_cases c : e.readU64 (r 1+16) = 0x91375b5fed85b41c
      · by_cases d : e.readU64 (r 1+24) = 0xa900ff7e85f58c3a
        · iterate 14 (rw [halts_iff] at h; simp [*] at h)
          have key : Kit.key e (r 1) = Kit.tokenProgramKey := by unfold Kit.key; rw [a,b,c,d]; rfl
          exact ⟨_,⟨rfl,rfl,rfl,rfl,rfl⟩,fun _ => Or.inl key,h⟩
        · iterate 12 (rw [halts_iff] at h; simp [*] at h)
          apply fallback _ _ h
          simp [Kit.key, *]
      · iterate 10 (rw [halts_iff] at h; simp [*] at h)
        apply fallback _ _ h
        simp [Kit.key, *]
    · iterate 8 (rw [halts_iff] at h; simp [*] at h)
      apply fallback _ _ h
      simp [Kit.key, *]
  · iterate 6 (rw [halts_iff] at h; simp [*] at h)
    apply fallback _ _ h
    simp [Kit.key, *]
end FarmAudit.Guard
