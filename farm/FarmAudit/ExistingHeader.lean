import FarmAudit.FarmEntryPoints
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser

private theorem enter_continuation (r : Nat → UInt64) (hpc : pc = 792 ∨ pc = 1229 ∨ pc = 518)
    (rc : r 0 = 0) (h : Halts lean_farms.insns ⟨r,pc,fs,e⟩ (.exit 0 after)) :
    Halts lean_farms.insns ⟨Spec.set r 1 0,pc+2,fs,e⟩ (.exit 0 after) := by
  rcases hpc with rfl | rfl | rfl
  all_goals
    iterate 2 (rw [halts_iff] at h; simp [step, Src.get, alu64, jumpTaken, Spec.set, rc] at h)
    exact h

theorem existing_guard {op : FarmOp} (old : op ≠ .openFarm) (ret : f.ret = op.returnPC)
    (h : Halts lean_farms.insns ⟨r,beforeCheck op,[f],e⟩ (.exit 0 after)) :
    FarmHeader e (r 1) (r 2) ∧ ∃ u, u 6 = r 6 ∧ u 7 = r 7 ∧ u 8 = r 8 ∧
      u 9 = r 9 ∧ u 10 = r 10 ∧ Halts lean_farms.insns ⟨u,afterCheck op,[f],e⟩ (.exit 0 after) := by
  let pc := beforeCheck op
  let child : Frame := ⟨r 6,r 7,r 8,r 9,r 10,pc+1⟩
  let args := Spec.set r 10 (r 10+4096)
  have ins : lean_farms.insns.getD pc .bad = .call 235 := by
    change lean_farms.insns.getD (beforeCheck op) .bad = .call 235
    cases op with
    | openFarm => exact (old rfl).elim
    | claim => exact lean_farms_791
    | stake => exact lean_farms_1228
    | exit => exact lean_farms_517
  have nested : Halts lean_farms.insns ⟨args,235,[child,f],e⟩ (.exit 0 after) := by
    change Halts _ ⟨r,pc,[f],e⟩ _ at h
    rw [halts_iff] at h
    have room : ¬([f].length + 1 ≥ 64) := by change ¬(2 ≥ 64); decide
    simp only [step,ins,room,ite_false] at h
    exact h
  have pair : (child.ret,f.ret) = (792,147) ∨ (child.ret,f.ret) = (1229,168) ∨
      (child.ret,f.ret) = (518,126) := by
    change (beforeCheck op+1,f.ret) = _ ∨ (beforeCheck op+1,f.ret) = _ ∨ (beforeCheck op+1,f.ret) = _
    rw [ret]
    cases op with
    | openFarm => exact (old rfl).elim
    | stake => exact Or.inr (Or.inl rfl)
    | claim => exact Or.inl rfl
    | exit => exact Or.inr (Or.inr rfl)
  obtain ⟨header,u,rc,six,seven,eight,nine,ten,tail⟩ :=
    checked_header (f := child) (fs := [f]) (by change 3 < 64; decide) (caller_zero pair) nested
  have pcs : child.ret = 792 ∨ child.ret = 1229 ∨ child.ret = 518 := by
    rcases pair with q | q | q
    · exact Or.inl (Prod.mk.inj q).1
    · exact Or.inr (Or.inl (Prod.mk.inj q).1)
    · exact Or.inr (Or.inr (Prod.mk.inj q).1)
  have next := enter_continuation u pcs rc tail
  have dst : child.ret+2 = afterCheck op := by
    change beforeCheck op+1+2 = afterCheck op
    cases op with
    | openFarm => exact (old rfl).elim
    | stake | claim | exit => rfl
  rw [dst] at next
  exact ⟨header,Spec.set u 1 0,six,seven,eight,nine,ten,next⟩
end FarmAudit.Guard
