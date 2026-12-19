import FarmAudit.ParserMarkers
namespace FarmAudit.Parser
open LeanSVM Spec Spec.Built FarmSafety

inductive FarmOp where | openFarm | stake | claim | exit deriving DecidableEq, Repr
def FarmOp.tag : FarmOp → UInt8 | .openFarm => 0 | .stake => 1 | .claim => 2 | .exit => 3
def FarmOp.length : FarmOp → UInt64 | .openFarm => 26 | .stake => 9 | .claim => 1 | .exit => 1
def FarmOp.body : FarmOp → Nat | .openFarm => 173 | .stake => 152 | .claim => 131 | .exit => 110

theorem error_block (r : Nat → UInt64) (e : SvmState)
    (ix : lean_farms.insns.getD pc .bad = .lddw 1 code) (j : lean_farms.insns.getD (pc+2) .bad = .ja 192)
    (nz : code ≠ 0) : ¬ Finishes ⟨r,pc,[],e⟩ after := by
  intro obs
  let v := set r 1 code
  have a : Run 1 ⟨r,pc,[],e⟩ ⟨v,pc+2,[],e⟩ := (Run.zero _).snoc (by simp only [step,ix]; rfl)
  have b : Run 2 _ ⟨v,192,[],e⟩ := a.snoc (by simp only [step,j])
  have c : Run 3 _ ⟨set v 0 code,193,[],e⟩ := b.snoc (by simp only [step,lean_farms_192]; rfl)
  exact different_exit (finish_tail c obs) (n := 1) (s := e) (code := code)
    (by simp only [runI,step,lean_farms_193]; rfl) nz

theorem nonempty (r : Nat → UInt64) (e : SvmState) (obs : Finishes ⟨r,89,[],e⟩ after) :
    r 7 ≠ 0 := by
  intro z
  have a : Run 1 ⟨r,89,[],e⟩ ⟨r,90,[],e⟩ := (Run.zero _).snoc (by simp only [step,lean_farms_89,Src.get,z]; rfl)
  exact error_block r e lean_farms_90 lean_farms_92 (by decide) (finish_tail a obs)

private theorem eq_jump (r : Nat → UInt64) (e : SvmState)
    (ins : lean_farms.insns.getD pc .bad = .jmp true 0x10 d (.imm imm) dest) (h : r d = imm) :
    step lean_farms.insns ⟨r,pc,[],e⟩ = .running ⟨r,dest,[],e⟩ := by
  have gate : jumpTaken 16 (r d) imm = true := beq_iff_eq.mpr h
  simp only [step,ins,Src.get,ite_true,gate]

private theorem ne_jump (r : Nat → UInt64) (e : SvmState)
    (ins : lean_farms.insns.getD pc .bad = .jmp true 0x10 d (.imm imm) dest) (h : r d ≠ imm) :
    step lean_farms.insns ⟨r,pc,[],e⟩ = .running ⟨r,pc+1,[],e⟩ := by
  have gate : jumpTaken 16 (r d) imm = false := beq_eq_false_iff_ne.mpr h
  simp only [step,ins,Src.get,ite_true,gate,Bool.false_eq_true,ite_false]

theorem classify (r : Nat → UInt64) (e : SvmState) (obs : Finishes ⟨r,99,[],e⟩ after) :
    ∃ op : FarmOp, r 1 = op.tag.toUInt64 ∧ r 7 = op.length ∧ ∃ n, Run n ⟨r,99,[],e⟩ ⟨r,op.body,[],e⟩ := by
  let a := Run.zero (Mach.mk r 99 [] e)
  by_cases h0 : r 1 = 0
  · have j := a.snoc (eq_jump r e lean_farms_99 h0)
    have len := compare_passed r e 169 7 26 (finish_tail j obs) lean_farms_169 lean_farms_170 lean_farms_172 (by decide)
    exact ⟨.openFarm,h0,len,_,j.snoc (eq_jump r e lean_farms_169 len)⟩
  have j1 := a.snoc (ne_jump r e lean_farms_99 h0)
  by_cases h1 : r 1 = 1
  · have j := j1.snoc (eq_jump r e lean_farms_100 h1)
    have len := compare_passed r e 148 7 9 (finish_tail j obs) lean_farms_148 lean_farms_149 lean_farms_151 (by decide)
    exact ⟨.stake,h1,len,_,j.snoc (eq_jump r e lean_farms_148 len)⟩
  have j2 := j1.snoc (ne_jump r e lean_farms_100 h1)
  by_cases h2 : r 1 = 2
  · have j := j2.snoc (eq_jump r e lean_farms_101 h2)
    have len := compare_passed r e 127 7 1 (finish_tail j obs) lean_farms_127 lean_farms_128 lean_farms_130 (by decide)
    exact ⟨.claim,h2,len,_,j.snoc (eq_jump r e lean_farms_127 len)⟩
  have j3 := j2.snoc (ne_jump r e lean_farms_101 h2)
  by_cases h3 : r 1 = 3
  · have j := j3.snoc (eq_jump r e lean_farms_102 h3)
    have len := compare_passed r e 106 7 1 (finish_tail j obs) lean_farms_106 lean_farms_107 lean_farms_109 (by decide)
    exact ⟨.exit,h3,len,_,j.snoc (eq_jump r e lean_farms_106 len)⟩
  exact False.elim (error_block r e lean_farms_103 lean_farms_105 (by decide)
    (finish_tail (j3.snoc (ne_jump r e lean_farms_102 h3)) obs))
end FarmAudit.Parser
