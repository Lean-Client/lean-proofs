import FarmAudit.ScanVerdict
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser
attribute [local simp] step Src.get alu64 jumpTaken load Spec.set

def TokenOK (e : SvmState) (token mint : UInt64) : Prop :=
  TokenId e (token+8) ∧ Mint2022Ok (fun j => e.mem (mint+88+j)) (e.readU64 (mint+80))

theorem token_of_success (r : Nat → UInt64) (room : (f::fs).length + 1 < 64)
    (zero : ZeroReturn f.ret fs e after)
    (h : Halts lean_farms.insns ⟨r,328,f::fs,e⟩ (.exit 0 after)) : TokenOK e (r 1) (r 2) := by
  have limit : ¬64 ≤ fs.length+2 := by simp at room; omega
  iterate 3 (rw [halts_iff] at h; simp [*] at h)
  obtain ⟨v,keep,key,tail⟩ := token_id_of_return h
  change Halts _ ⟨v,331,f::fs,e⟩ _ at tail
  have six : v 6 = r 2 := keep.six
  by_cases empty : v 0 = 0
  · iterate 4 (rw [halts_iff] at tail; simp [*] at tail)
    have bad := zero _ tail
    simp at bad
  · refine ⟨key empty,?_⟩
    clear h key keep
    iterate 8 (rw [halts_iff] at tail; simp [*] at tail)
    have scanZero : ZeroReturn 339 (f::fs) e after := by
      intro u hu
      rw [halts_iff] at hu; simp at hu
      have rc := zero _ hu
      exact rc
    have scan {u : Nat → UInt64} {g : Frame} (endPc : g.ret = 339)
        (hs : Halts lean_farms.insns ⟨u,307,g::f::fs,e⟩ (.exit 0 after)) (count : (u 4).toNat = 8) :=
      scan_of_zero 8 u count (by rw [endPc]; exact scanZero : ZeroReturn g.ret (f::fs) e after) hs
    have result := scan (g := _) (by rfl) tail rfl
    exact result

theorem token_guard (r : Nat → UInt64) (room : (f::fs).length + 1 < 64)
    (zero : ZeroReturn f.ret fs e after)
    (h : Halts lean_farms.insns ⟨r,328,f::fs,e⟩ (.exit 0 after)) :
    TokenOK e (r 1) (r 2) ∧ Returned f fs e (.exit 0 after) (· = 0) := by
  have ok := token_of_success r room zero h
  obtain ⟨_,v,trace,rc,keep⟩ := token_return r f fs e room ok.1 ok.2
  obtain ⟨_,rest⟩ := finish_tail trace (halts_run h)
  exact ⟨ok,v,keep,rc,runI_halts rest⟩
end FarmAudit.Guard
