import FarmAudit.WalkMemory

namespace FarmAudit
open Spec LeanSVM Spec.Built FarmSafety

set_option maxRecDepth 4096
set_option maxHeartbeats 900000

private theorem spill (pc : Nat) (off : UInt64) (r : Nat → UInt64) (e : SvmState)
    (ins : lean_farms.insns.getD pc .bad = .store 8 10 (.reg 0) off) :
    step lean_farms.insns ⟨r,pc,[],e⟩ =
      .running ⟨r,pc+1,[],e.writeU64 (r 10 + off) (r 0)⟩ := by
  simp only [step,ins]; rfl

private theorem reload (r : Nat → UInt64) (e : SvmState) (v : UInt64)
    (val : e.readU64 (r 10 + 0xffffffffffffffc0) = v) :
    step lean_farms.insns ⟨r,4,[],e⟩ = .running ⟨set r 0 v,5,[],e⟩ := by
  simp only [step,lean_farms_4]
  change Out.running ⟨set r 0 (e.readU64 _),5,[],e⟩ = _
  rw [val]

attribute [local irreducible] SvmState.writeU64 SvmState.readU64

/-- Concrete input registers and both saved ABI words at the first call site. -/
theorem boot_first_account {pid p d : Key} {c : Chain} {s : SvmState}
    (call : ExitCall LeanFarms.adapter pid c s p d) :
    ∃ r e, Run 8 (start lean_farms s) ⟨r,8,[],e⟩ ∧
      r 1 = entry s 0 ∧ r 10 = 0x200001000 ∧
      e.readU64 0x200000fc0 = 0x400000000 ∧
      e.readU64 0x200000fc8 = s.readU64 0x400000000 ∧ e.readU64 0x200000fb8 = entry s 0 ∧ InputAgrees s e := by
  let r := set (set (fun _ => (0 : UInt64)) 1 0x400000000) 10 0x200001000
  let e₁ := s.writeU64 0x200000fc0 0x400000000
  let n := s.readU64 0x400000000
  let r₁ := set r 0 n
  let e₂ := e₁.writeU64 0x200000fc8 n
  let r₂ := set r₁ 0 0x400000000
  let r₃ := set r₂ 0 0x400000008
  let e₃ := e₂.writeU64 0x200000fb8 0x400000008
  let r₄ := set r₃ 1 0x400000008
  have countOk : ¬ n < 8 := by
    have hn := (call.full 7 (by decide)).1
    change 7 < n.toNat at hn
    intro h
    have := UInt64.lt_iff_toNat_lt.mp h
    change n.toNat < 8 at this
    omega
  have rd : e₁.readU64 0x400000000 = n :=
    r64_w64_far (by unfold Far; decide : Far 0x400000000 8 0x200000fc0 8)
  have saved : e₂.readU64 0x200000fc0 = 0x400000000 := by
    dsimp only [e₂,e₁]
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000fc0 8 0x200000fc8 8),
      Kit.readU64_writeU64_same]
  have a : Run 1 (start lean_farms s) ⟨r,1,[],e₁⟩ :=
    (Run.zero _).snoc (by simp only [start,lean_farms_entry,step,lean_farms_0]; rfl)
  have b : Run 2 (start lean_farms s) ⟨r₁,2,[],e₁⟩ := a.snoc (by
    simp only [step,lean_farms_1]; change Out.running ⟨set r 0 (e₁.readU64 0x400000000),2,[],e₁⟩ = _; rw [rd])
  have sp1 : r₁ 10 = 0x200001000 := rfl
  have sp3 : r₃ 10 = 0x200001000 := rfl
  have f : Run 3 (start lean_farms s) ⟨r₁,3,[],e₂⟩ := by
    have ins := spill 2 0xffffffffffffffc8 r₁ e₁ lean_farms_2
    have hp : r₁ 10 + 0xffffffffffffffc8 = 0x200000fc8 := by rw [sp1]; decide
    have hv : r₁ 0 = n := rfl
    rw [hp,hv] at ins
    exact b.snoc ins
  have g : Run 4 (start lean_farms s) ⟨r₁,4,[],e₂⟩ := f.snoc (by
    simp only [step,lean_farms_3]
    have gate : jumpTaken 160 (r₁ 0) 8 = false := by
      change decide (n < 8) = false
      exact decide_eq_false countOk
    simp only [Src.get, ite_true, gate, Bool.false_eq_true, ite_false])
  have h : Run 5 (start lean_farms s) ⟨r₂,5,[],e₂⟩ := g.snoc (reload r₁ e₂ 0x400000000 (by rw [sp1]; exact saved))
  have k : Run 6 (start lean_farms s) ⟨r₃,6,[],e₂⟩ := h.snoc (by simp only [step,lean_farms_5]; rfl)
  have l : Run 7 (start lean_farms s) ⟨r₃,7,[],e₃⟩ := by
    have ins := spill 6 0xffffffffffffffb8 r₃ e₂ lean_farms_6
    have hp : r₃ 10 + 0xffffffffffffffb8 = 0x200000fb8 := by rw [sp3]; decide
    have hv : r₃ 0 = 0x400000008 := rfl
    rw [hp,hv] at ins
    exact k.snoc ins
  have t : Run 8 (start lean_farms s) ⟨r₄,8,[],e₃⟩ := l.snoc (by simp only [step,lean_farms_7]; rfl)
  refine ⟨r₄,e₃,t,rfl,rfl,?_,?_,?_,?_⟩
  · dsimp only [e₃]
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000fc0 8 0x200000fb8 8)]
    exact saved
  · dsimp only [e₃,e₂]
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000fc8 8 0x200000fb8 8),
      Kit.readU64_writeU64_same]
  · exact Kit.readU64_writeU64_same _ _ _
  · exact input_spill (input_spill (input_spill (fun _ _ => rfl) _ _ (by decide)) _ _ (by decide)) _ _ (by decide)

end FarmAudit
