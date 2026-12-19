import FarmAudit.HandlerReduction
import Proof.Farm.KeyFn

namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Spec.Farm

/-- A return value that the caller can propagate to a successful top-level Exit. -/
def ZeroReturn (pc : Nat) (fs : List Frame) (e after : SvmState) : Prop :=
  ∀ r, Halts lean_farms.insns ⟨r,pc,fs,e⟩ (.exit 0 after) → r 0 = 0

attribute [local simp] step Src.get alu64 jumpTaken load Spec.set

theorem caller_zero {f : Frame} (pair : (pc,f.ret) = (792,147) ∨ (pc,f.ret) = (1229,168) ∨
    (pc,f.ret) = (518,126)) : ZeroReturn pc [f] e after := by
  intro r h
  apply Classical.byContradiction
  intro nz
  rcases pair with a | a | a
  all_goals
    obtain ⟨rfl,ret⟩ := Prod.mk.inj a
    iterate 5 (rw [halts_iff] at h; simp [*] at h)

def FarmHeader (e : SvmState) (farm program : UInt64) : Prop :=
  e.readU8 (farm+2) ≠ 0 ∧ keyEqB e (farm+40) program = true ∧
  e.readU64 (farm+80) = 152 ∧ e.readU64 (farm+88) = 0x3130304d5241464c

private theorem compare_call : KeyCallAt lean_farms.insns 243 209 := by
  simp [KeyCallAt, KeyFnAt]

/-- On any successful continuation that propagates errors, the deployed checkFarm has
validated all four header fields, and returned to the caller with its saved registers. -/
theorem checked_header {r : Nat → UInt64} {f : Frame} {fs : List Frame}
    (depth : (f::fs).length + 1 < 64) (zero : ZeroReturn f.ret fs e after)
    (h : Halts lean_farms.insns ⟨r,235,f::fs,e⟩ (.exit 0 after)) :
    FarmHeader e (r 1) (r 2) ∧ ∃ u, u 0 = 0 ∧ u 6 = f.r6 ∧ u 7 = f.r7 ∧ u 8 = f.r8 ∧
      u 9 = f.r9 ∧ u 10 = f.r10 ∧ Halts lean_farms.insns ⟨u,f.ret,fs,e⟩ (.exit 0 after) := by
  by_cases flag : e.readU8 (r 1+2) = 0
  · iterate 7 (rw [halts_iff] at h; simp [*] at h)
    have bad := zero _ h
    simp at bad
  · have nz : (e.readU8 (r 1+2)).toUInt64 ≠ 0 :=
      fun z => flag ((u8_toUInt64_eq _ 0 (by decide)).mp z)
    iterate 5 (rw [halts_iff] at h; simp [*] at h)
    obtain ⟨u,rc,six,_,_,_,_,h⟩ := keyfn_call compare_call _ _ _ depth h
    simp at rc six
    by_cases keys : keyEqB e (r 1+40) (r 2) = true
    · simp [*] at rc
      by_cases len : e.readU64 (r 1+80) = 152
      · by_cases tag : e.readU64 (r 1+88) = 0x3130304d5241464c
        · iterate 9 (rw [halts_iff] at h; simp [*] at h)
          exact ⟨⟨flag,keys,len,tag⟩,_,rfl,rfl,rfl,rfl,rfl,rfl,h⟩
        · iterate 9 (rw [halts_iff] at h; simp [*] at h)
          have bad := zero _ h
          simp at bad
      · iterate 8 (rw [halts_iff] at h; simp [*] at h)
        have bad := zero _ h
        simp at bad
    · simp [*] at rc
      iterate 4 (rw [halts_iff] at h; simp [*] at h)
      have bad := zero _ h
      simp at bad

end FarmAudit.Guard
