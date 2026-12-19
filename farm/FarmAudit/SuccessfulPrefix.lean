import FarmAudit.ReachExit
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

def Finishes (m : Mach) (after : SvmState) := ∃ n, runI lean_farms.insns n m = some (.exit 0 after)

theorem finish_tail (trace : Run n m v) (ok : Finishes m after) : Finishes v after := by
  induction trace with
  | zero => exact ok
  | snoc _ step ih =>
    obtain ⟨fuel,h⟩ := ih ok
    cases fuel with
    | zero => simp only [runI, reduceCtorEq] at h
    | succ k => exact ⟨k,by simpa only [runI,step] using h⟩

theorem different_exit (ok : Finishes m after) (bad : runI lean_farms.insns n m = some (.exit code s))
    (nz : code ≠ 0) : False := by
  obtain ⟨k,h⟩ := ok
  exact nz (Out.exit.inj (terminal_unique _ m bad h)).1

theorem compare_passed (r : Nat → UInt64) (e : SvmState) (pc d : Nat) (imm : UInt64)
    (obs : Finishes ⟨r,pc,[],e⟩ after)
    (instr : lean_farms.insns.getD pc .bad = .jmp true 0x10 d (.imm imm) dest)
    (reject : lean_farms.insns.getD (pc+1) .bad = .lddw 1 code)
    (jmp : lean_farms.insns.getD (pc+3) .bad = .ja 192) (nz : code ≠ 0) :
    r d = imm := by
  apply Classical.byContradiction
  intro no
  have cond : jumpTaken 16 (r d) imm = false := beq_eq_false_iff_ne.mpr no
  let m := fun pc (rs : Nat → UInt64) => Mach.mk rs pc [] e
  have test : Run 1 (m pc r) (m (pc+1) r) := (Run.zero _).snoc (by
    simp only [m,step,instr,Src.get,ite_true,cond,Bool.false_eq_true,ite_false])
  let v := set r 1 code
  have load : Run 2 (m pc r) (m (pc+3) v) := test.snoc (by simp only [m,step,reject]; rfl)
  have jump : Run 3 (m pc r) (m 192 v) := load.snoc (by simp only [m,step,jmp])
  let z := set v 0 code
  have ret : Run 4 (m pc r) (m 193 z) := jump.snoc (by simp only [m,step,lean_farms_192]; rfl)
  exact different_exit (finish_tail ret obs) (n := 1) (s := e) (code := code)
    (by simp only [m,runI,step,lean_farms_193]; rfl) nz
end FarmAudit
