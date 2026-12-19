import FarmAudit.TokenVerdict
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser
attribute [local simp] step Src.get alu64 jumpTaken load Spec.set

private theorem reject_scan (zero : ZeroReturn f.ret fs e after)
    (h : Halts lean_farms.insns ⟨r,326,f::fs,e⟩ (.exit 0 after)) : False := by
  iterate 2 (rw [halts_iff] at h; simp at h)
  have bad := zero _ h
  simp at bad

/-- Invert the actual bounded TLV scan, including the exhausted-counter case. -/
theorem scan_of_zero (n : Nat) (r : Nat → UInt64) (count : (r 4).toNat = n)
    (zero : ZeroReturn f.ret fs e after)
    (h : Halts lean_farms.insns ⟨r,307,f::fs,e⟩ (.exit 0 after)) :
    extsAllowed (fun j => e.mem (r 1+j)) (r 2) n (r 3) = true := by
  induction n generalizing r with
  | zero =>
    have z : r 4 = 0 := UInt64.toNat_inj.mp count
    rw [halts_iff] at h
    simp [z] at h
    exact (reject_scan zero h).elim
  | succ n ih =>
    have nz : r 4 ≠ 0 := by intro eq; rw [eq] at count; contradiction
    by_cases short : r 2 < r 3+4
    · simp [extsAllowed,short]
    by_cases empty : e.readU16 (r 1+r 3) = 0
    · simp [extsAllowed,LeanFarms.u16At_view,short,empty]
    have ne : (e.readU16 (r 1+r 3)).toUInt64 ≠ 0 := by
      intro eq
      exact empty (UInt16.toNat_inj.mp (congrArg UInt64.toNat eq))
    iterate 8 (rw [halts_iff] at h; simp [*] at h)
    by_cases lo : (e.readU16 (r 1+r 3)).toUInt64 < 18
    · rw [halts_iff] at h; simp [*] at h
      exact (reject_scan zero h).elim
    rw [halts_iff] at h; simp [*] at h
    by_cases hi : 23 < (e.readU16 (r 1+r 3)).toUInt64
    · rw [halts_iff] at h; simp [*] at h
      exact (reject_scan zero h).elim
    iterate 8 (rw [halts_iff] at h; simp [*] at h)
    have narrower : 18 ≤ e.readU16 (r 1+r 3) ∧ e.readU16 (r 1+r 3) ≤ 23 := by
      rw [UInt64.lt_iff_toNat_lt] at lo hi
      constructor
      · apply UInt16.le_iff_toNat_le.mpr; exact Nat.le_of_not_lt lo
      · apply UInt16.le_iff_toNat_le.mpr; exact Nat.le_of_not_lt hi
    have dec : (r 4 + 0xffffffffffffffff).toNat = n := by
      rw [UInt64.toNat_add,count]
      have bd := (r 4).toNat_lt
      change (n+1+18446744073709551615) % (2^64) = n
      omega
    have lift {u : Nat → UInt64} (hh : Halts lean_farms.insns ⟨u,307,f::fs,e⟩ (.exit 0 after)) (hn : (u 4).toNat = n) := ih u hn hh
    have rest := lift h dec
    simp only [extsAllowed,ite_eq_right short,LeanFarms.u16At_view,ite_eq_right empty,
      Bool.and_eq_true,extAllowed,decide_eq_true_eq]
    refine ⟨narrower,?_⟩
    simpa [UInt64.add_comm (r 3+2) (r 1)] using rest
end FarmAudit.Guard
