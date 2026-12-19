import FarmAudit.OpenFundingContract
namespace FarmAudit.Guard.Opening
open LeanSVM Spec Spec.Built Spec.Farm FarmSafety Parser
attribute [local simp] step Src.get alu64 jumpTaken load Spec.set

/-- Check-vault preserves these two bindings on the paths that continue inside the helper. -/
def VaultCursor (e after : SvmState) (f : Frame) (fs : List Frame) (pc : Nat) (vault auth : UInt64) : Prop :=
  ∃ r, r 6 = vault ∧ r 7 = auth ∧ Halts lean_farms.insns ⟨r,pc,f::fs,e⟩ (.exit 0 after)

theorem vault_program (r : Nat → UInt64) (room : (f::fs).length+1 < 64)
    (zero : ZeroReturn f.ret fs e after)
    (h : Halts lean_farms.insns ⟨r,1684,f::fs,e⟩ (.exit 0 after)) :
    TokenId e (r 1+40) ∧ VaultCursor e after f fs 1691 (r 1) (r 2) := by
  have limit : ¬64 ≤ fs.length+2 := by simp at room; omega
  iterate 5 (rw [halts_iff] at h; simp [*] at h)
  obtain ⟨v,keep,key,tail⟩ := token_id_of_return h
  change Halts _ ⟨v,1689,f::fs,e⟩ _ at tail
  have six : v 6 = r 1 := keep.six
  have seven : v 7 = r 2 := keep.seven
  by_cases empty : v 0 = 0
  · iterate 4 (rw [halts_iff] at tail; simp [*] at tail)
    have bad := zero _ tail
    simp at bad
  · iterate 2 (rw [halts_iff] at tail; simp [*] at tail)
    refine ⟨key empty,_,?_,?_,tail⟩ <;> assumption

def VaultLayout (e : SvmState) (v : UInt64) : Prop :=
  e.readU64 (v+80) = 165 ∨
    (e.readU64 (v+80) = 170 ∧ e.readU8 (v+253) = 2 ∧ e.readU32 (v+254) = 7)

theorem reject_layout (zero : ZeroReturn f.ret fs e after)
    (h : Halts lean_farms.insns ⟨r,1732,f::fs,e⟩ (.exit 0 after)) (nz : r 1 ≠ 0) : False := by
  iterate 2 (rw [halts_iff] at h; simp at h)
  exact nz (zero _ h)

theorem vault_layout (zero : ZeroReturn f.ret fs e after) (cur : VaultCursor e after f fs 1691 v a) :
    VaultLayout e v ∧ VaultCursor e after f fs 1705 v a := by
  obtain ⟨r,six,seven,h⟩ := cur
  by_cases plain : e.readU64 (v+80) = 165
  · iterate 2 (rw [halts_iff] at h; simp [*] at h)
    refine ⟨Or.inl plain,_,?_,?_,h⟩ <;> assumption
  by_cases ext : e.readU64 (v+80) = 170
  case neg =>
    iterate 6 (rw [halts_iff] at h; simp [*] at h)
    exact (reject_layout zero h (by simp)).elim
  by_cases tag : e.readU8 (v+253) = 2
  case neg =>
    iterate 8 (rw [halts_iff] at h; simp [*] at h)
    exact (reject_layout zero h (by simp)).elim
  by_cases immutable : e.readU32 (v+254) = 7
  case neg =>
    have wide : (e.readU32 (v+254)).toUInt64 ≠ 7 := fun h => immutable (by simpa using congrArg UInt64.toUInt32 h)
    iterate 10 (rw [halts_iff] at h; simp [*] at h)
    exact (reject_layout zero h (by simp)).elim
  iterate 8 (rw [halts_iff] at h; simp [*] at h)
  refine ⟨Or.inr ⟨ext,tag,immutable⟩,_,?_,?_,h⟩ <;> assumption

end FarmAudit.Guard.Opening
