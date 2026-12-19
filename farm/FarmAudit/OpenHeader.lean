import FarmAudit.FarmEntryPoints
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Spec.Farm
attribute [local simp] step Src.get alu64 jumpTaken load Spec.set

/-- Open uses an empty account tag, and requires a signature on the farm itself. -/
def FreshHeader (e : SvmState) (farm program : UInt64) : Prop :=
  e.readU8 (farm+1) ≠ 0 ∧ e.readU8 (farm+2) ≠ 0 ∧ keyEqB e (farm+40) program = true ∧
  e.readU64 (farm+80) = 152 ∧ e.readU64 (farm+88) = 0

private theorem open_compare_call : KeyCallAt lean_farms.insns 1763 209 := by
  simp [KeyCallAt, KeyFnAt]

private theorem open_body {r : Nat → UInt64} {f : Frame} (ret : f.ret = 191)
    (h : Halts lean_farms.insns ⟨r,1761,[f],e⟩ (.exit 0 after)) :
    keyEqB e (r 6+40) (r 2) = true ∧ e.readU64 (r 6+80) = 152 ∧ e.readU64 (r 6+88) = 0 ∧
    ∃ u, u 6 = r 6 ∧ u 7 = r 7 ∧ u 8 = r 8 ∧ u 9 = r 9 ∧ u 10 = r 10 ∧
      Halts lean_farms.insns ⟨u,1773,[f],e⟩ (.exit 0 after) := by
  iterate 2 (rw [halts_iff] at h; simp at h)
  obtain ⟨u,rc,six,seven,eight,nine,ten,h⟩ := keyfn_call open_compare_call _ _ _ (by change 2 < 64; decide) h
  simp at rc six seven eight nine ten
  by_cases keys : keyEqB e (r 6+40) (r 2) = true
  · simp [*] at rc
    by_cases len : e.readU64 (r 6+80) = 152
    · by_cases tag : e.readU64 (r 6+88) = 0
      · iterate 6 (rw [halts_iff] at h; simp [*] at h)
        exact ⟨keys,len,tag,(Spec.set (Spec.set (Spec.set u 1 1) 1 152) 1 0),by exact six,by exact seven,by exact eight,by exact nine,by exact ten,h⟩
      · iterate 9 (rw [halts_iff] at h; simp [*] at h)
    · iterate 9 (rw [halts_iff] at h; simp [*] at h)
  · simp [*] at rc
    iterate 5 (rw [halts_iff] at h; simp [*] at h)

theorem open_guard {r : Nat → UInt64} {f : Frame} (ret : f.ret = 191)
    (h : Halts lean_farms.insns ⟨r,1751,[f],e⟩ (.exit 0 after)) :
    FreshHeader e (r 6) (r 2) ∧ ∃ u, u 6 = r 6 ∧ u 7 = r 7 ∧ u 8 = r 8 ∧
      u 9 = r 9 ∧ u 10 = r 10 ∧ Halts lean_farms.insns ⟨u,1773,[f],e⟩ (.exit 0 after) := by
  by_cases sign : e.readU8 (r 6+1) = 0
  · iterate 7 (rw [halts_iff] at h; simp [*] at h)
  · have ns : (e.readU8 (r 6+1)).toUInt64 ≠ 0 :=
      fun z => sign ((u8_toUInt64_eq _ 0 (by decide)).mp z)
    iterate 2 (rw [halts_iff] at h; simp [*] at h)
    by_cases write : e.readU8 (r 6+2) = 0
    · iterate 7 (rw [halts_iff] at h; simp [*] at h)
    · have nw : (e.readU8 (r 6+2)).toUInt64 ≠ 0 :=
        fun z => write ((u8_toUInt64_eq _ 0 (by decide)).mp z)
      iterate 2 (rw [halts_iff] at h; simp [*] at h)
      obtain ⟨keys,len,tag,tail⟩ := open_body ret h
      exact ⟨⟨sign,write,keys,len,tag⟩,tail⟩

end FarmAudit.Guard
