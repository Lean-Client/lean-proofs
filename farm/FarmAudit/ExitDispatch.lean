import FarmAudit.Built.lean_farms_insns

namespace FarmAudit
open LeanSVM Spec Spec.Built

/-- Dispatch after the tag load, for Exit (tag 3) and the one-byte instruction length. -/
theorem exit_dispatch (r : Nat → UInt64) (frames : List Frame) (env : SvmState)
    (tag : r 1 = 3) (len : r 7 = 1) :
    let s := fun pc => Mach.mk r pc frames env
    let next := fun a b => step lean_farms.insns (s a) = .running (s b)
    next 99 100 ∧ next 100 101 ∧ next 101 102 ∧ next 102 106 ∧ next 106 110 := by
  dsimp only
  simp only [step, lean_farms_99, lean_farms_100, lean_farms_101, lean_farms_102,
    lean_farms_106, Src.get, tag, len]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The call in the Exit branch targets PC 502 and pushes return PC 126. -/
theorem exit_call (r : Nat → UInt64) (frames : List Frame) (env : SvmState)
    (room : frames.length + 1 < 64) :
    step lean_farms.insns ⟨r, 125, frames, env⟩ =
      .running ⟨set r 10 (r 10 + 4096), 502, ⟨r 6, r 7, r 8, r 9, r 10, 126⟩ :: frames, env⟩ := by
  simp only [step, lean_farms_125, ite_eq_right (Nat.not_le_of_gt room)]

/-- One ordinary machine step from any PC in the argument setup block. -/
theorem exit_setup_step (pc : Nat) (lo : 110 ≤ pc) (hi : pc < 125)
    (r : Nat → UInt64) (frames : List Frame) (env : SvmState) :
    ∃ r' env', step lean_farms.insns ⟨r, pc, frames, env⟩ =
      .running ⟨r', pc + 1, frames, env'⟩ := by
  have casesPC : pc = 110 ∨ pc = 111 ∨ pc = 112 ∨ pc = 113 ∨ pc = 114 ∨ pc = 115 ∨ pc = 116 ∨ pc = 117 ∨ pc = 118 ∨ pc = 119 ∨ pc = 120 ∨ pc = 121 ∨ pc = 122 ∨ pc = 123 ∨ pc = 124 := by omega
  rcases casesPC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [step, lean_farms_110]
    exact ⟨_, _, rfl⟩
  · simp only [step, lean_farms_111]
    exact ⟨_, _, rfl⟩
  · simp only [step, lean_farms_112]
    exact ⟨_, _, rfl⟩
  · simp only [step, lean_farms_113]
    exact ⟨_, _, rfl⟩
  · simp only [step, lean_farms_114]
    exact ⟨_, _, rfl⟩
  · simp only [step, lean_farms_115]
    exact ⟨_, _, rfl⟩
  · simp only [step, lean_farms_116]
    exact ⟨_, _, rfl⟩
  · simp only [step, lean_farms_117]
    exact ⟨_, _, rfl⟩
  · simp only [step, lean_farms_118]
    exact ⟨_, _, rfl⟩
  · simp only [step, lean_farms_119]
    exact ⟨_, _, rfl⟩
  · simp only [step, lean_farms_120]
    exact ⟨_, _, rfl⟩
  · simp only [step, lean_farms_121]
    exact ⟨_, _, rfl⟩
  · simp only [step, lean_farms_122]
    exact ⟨_, _, rfl⟩
  · simp only [step, lean_farms_123]
    exact ⟨_, _, rfl⟩
  · simp only [step, lean_farms_124]
    exact ⟨_, _, rfl⟩

/-- Execution of exactly n running steps of this ELF in the kit's semantics. -/
inductive Run : Nat → Mach → Mach → Prop where
  | zero (m) : Run 0 m m
  | snoc : Run n m u → step lean_farms.insns u = .running v → Run (n+1) m v

theorem exit_reaches_handler (r : Nat → UInt64) (frames : List Frame) (env : SvmState)
    (tag : r 1 = 3) (len : r 7 = 1) (room : frames.length + 1 < 64) :
    ∃ m, Run 21 ⟨r, 99, frames, env⟩ m ∧ m.pc = 502 ∧
      m.frames.head?.map Frame.ret = some 126 := by
  obtain ⟨a,b,c,d,e⟩ := exit_dispatch r frames env tag len
  have dispatch := (((((Run.zero _).snoc a).snoc b).snoc c).snoc d).snoc e
  have setup (i : Nat) (h : i ≤ 15) :
      ∃ r' env', Run (5+i) ⟨r, 99, frames, env⟩ ⟨r', 110+i, frames, env'⟩ := by
    induction i with
    | zero => exact ⟨_, _, dispatch⟩
    | succ i ih =>
      obtain ⟨r', env', pathSoFar⟩ := ih (by omega)
      obtain ⟨_, _, next⟩ := exit_setup_step (110+i) (by omega) (by omega) r' frames env'
      exact ⟨_, _, pathSoFar.snoc next⟩
  obtain ⟨r', env', pathSoFar⟩ := setup 15 (by decide)
  exact ⟨_, pathSoFar.snoc (exit_call r' frames env' room), rfl, rfl⟩

end FarmAudit
