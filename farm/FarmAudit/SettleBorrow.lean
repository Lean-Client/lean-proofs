import FarmAudit.ClaimSettleContract
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser

def CallerStack (fs : List Frame) : Prop :=
  ∃ f g, fs = [f,g] ∧ f.ret ∈ [903,976,1039,1100] ∧ g.ret = 147

private theorem bad_caller (pc : Nat) (instr : lean_farms.insns.getD pc .bad = .alu true 0xb0 1 (.reg 0))
    (br : lean_farms.insns.getD (pc+1) .bad = .jmp true 0x50 1 (.imm 0) 1159)
    (r : Nat → UInt64) (code : r 0 = 0x1800000000) (ret : g.ret = 147)
    (h : Halts lean_farms.insns ⟨r,pc,[g],e⟩ (.exit 0 after)) : False := by
  rw [halts_iff] at h; simp [step,instr,Src.get,alu64,code] at h
  rw [halts_iff] at h; simp [step,br,Src.get,jumpTaken,Spec.set] at h
  iterate 3 (rw [halts_iff] at h; simp [step,Src.get,alu64,Spec.set,ret] at h)

theorem reject_settle (r : Nat → UInt64) (code : r 1 = 0x1800000000) (callers : CallerStack fs)
    (h : Halts lean_farms.insns ⟨r,772,fs,e⟩ (.exit 0 after)) : False := by
  obtain ⟨f,g,rfl,valid,ret⟩ := callers
  iterate 2 (rw [halts_iff] at h; simp [step,Src.get,alu64,code] at h)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at valid
  rcases valid with h0|h0|h0|h0 <;> rw [h0] at h
  · exact bad_caller 903 lean_farms_903 lean_farms_904 _ rfl ret h
  · exact bad_caller 976 lean_farms_976 lean_farms_977 _ rfl ret h
  · exact bad_caller 1039 lean_farms_1039 lean_farms_1040 _ rfl ret h
  · exact bad_caller 1100 lean_farms_1100 lean_farms_1101 _ rfl ret h

/-- Every overflow block below copies the same status code and jumps to the common return. -/
theorem no_error_block (pc : Nat) (instr : lean_farms.insns.getD pc .bad = .lddw 1 0x1800000000)
    (jump : lean_farms.insns.getD (pc+2) .bad = .ja 772) (callers : CallerStack fs)
    (r : Nat → UInt64) (h : Halts lean_farms.insns ⟨r,pc,fs,e⟩ (.exit 0 after)) : False := by
  rw [halts_iff] at h; simp only [step,instr] at h
  rw [halts_iff] at h; simp only [step,jump] at h
  exact reject_settle _ rfl callers h

theorem settle_guard (pc src : Nat) (instr : lean_farms.insns.getD pc .bad = .jmp true 0xb0 src (.reg 3) dest)
    (err : lean_farms.insns.getD (pc+1) .bad = .lddw 1 0x1800000000)
    (br : lean_farms.insns.getD (pc+1+2) .bad = .ja 772) (callers : CallerStack fs)
    (r : Nat → UInt64) (h : Halts lean_farms.insns ⟨r,pc,fs,e⟩ (.exit 0 after)) :
    r src ≤ r 3 ∧ Halts lean_farms.insns ⟨r,dest,fs,e⟩ (.exit 0 after) := by
  rw [halts_iff] at h
  by_cases pass : r src ≤ r 3
  · have yes : jumpTaken 176 (r src) (r 3) = true := decide_eq_true pass
    simp only [step,instr,Src.get,ite_true,yes] at h
    exact ⟨pass,h⟩
  · have no : jumpTaken 176 (r src) (r 3) = false := decide_eq_false pass
    simp only [step,instr,Src.get,ite_true,no,Bool.false_eq_true,ite_false] at h
    exact False.elim (no_error_block _ err br callers r h)

abbrev amount (s : SvmState) := s.readU64 (entry s 1+160)
abbrev markLo (s : SvmState) := s.readU64 (entry s 1+168)
abbrev markHi (s : SvmState) := s.readU64 (entry s 1+176)
abbrev pending (s : SvmState) := s.readU64 (entry s 1+184)
abbrev borrow (lo mark : UInt64) : UInt64 := if mark ≤ lo then 0 else 1

private theorem read_pos (ag : InputAgrees s e) (rg : InRegion (entry s 1)) (off : UInt64) (small : off.toNat ≤ 96) :
    e.readU64 (entry s 1+88+off) = s.readU64 (entry s 1+(88+off)) := by
  rw [UInt64.add_assoc]
  apply Kit.readU64_congr
  intro j hj
  apply ag
  have tiny := UInt64.lt_iff_toNat_lt.mp hj
  change j.toNat < 8 at tiny
  obtain ⟨bot,top⟩ := rg
  rw [UInt64.toNat_add,UInt64.toNat_add,UInt64.toNat_add]
  change 0x400000000 ≤ (((entry s 1).toNat + (88 + off.toNat) % (2^64)) % (2^64) + j.toNat) % (2^64)
  omega

theorem settle_load (r : Nat → UInt64) (rg : InRegion (entry s 1)) (ag : InputAgrees s e)
    (a : r 1 = entry s 1+88) (b : r 2 = lo) (c : r 3 = hi)
    (h : Halts lean_farms.insns ⟨r,707,fs,e⟩ o) :
    ∃ u, u 2 = lo ∧ u 3 = hi ∧ u 4 = amount s ∧ u 5 = markLo s ∧ u 6 = r 4 ∧
      u 7 = markHi s ∧ u 8 = pending s ∧ u 10 = r 10 ∧ Halts lean_farms.insns ⟨u,712,fs,e⟩ o := by
  have amt := read_pos ag rg 72 (by decide)
  have ml := read_pos ag rg 80 (by decide)
  have mh := read_pos ag rg 88 (by decide)
  have owed := read_pos ag rg 96 (by decide)
  iterate 5 (rw [halts_iff] at h; simp [step,Src.get,Spec.set,load,alu64,a,amt,ml,mh,owed] at h)
  refine ⟨_,?_,?_,?_,?_,?_,?_,?_,?_,h⟩
  all_goals first | exact b | exact c | rfl

theorem settle_borrow (r : Nat → UInt64) (callers : CallerStack fs)
    (h : Halts lean_farms.insns ⟨r,712,fs,e⟩ (.exit 0 after)) :
    r 7 ≤ r 3 ∧ borrow (r 2) (r 5) ≤ r 3 - r 7 ∧
    ∃ u, u 1 = borrow (r 2) (r 5) ∧ u 2 = r 2 ∧ u 3 = r 3 - r 7 ∧ u 4 = r 4 ∧
      u 5 = r 5 ∧ SavedRegs r u ∧ Halts lean_farms.insns ⟨u,725,fs,e⟩ (.exit 0 after) := by
  obtain ⟨hi,st⟩ := settle_guard 712 7 lean_farms_712 lean_farms_713 lean_farms_715 callers r h
  rw [halts_iff] at st; simp [step,alu64,Src.get] at st
  by_cases noBorrow : r 5 ≤ r 2
  · iterate 2 (rw [halts_iff] at st; simp [step,Src.get,jumpTaken,alu64,Spec.set,noBorrow] at st)
    obtain ⟨test,tail⟩ := settle_guard 721 1 lean_farms_721 lean_farms_722 lean_farms_724 callers _ st
    refine ⟨hi,?_,_,?_,?_,?_,?_,?_,?_,tail⟩
    · simp [borrow,noBorrow]
    · simp [borrow,noBorrow,Spec.set]
    all_goals first | rfl | exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · iterate 3 (rw [halts_iff] at st; simp [step,Src.get,jumpTaken,alu64,Spec.set,noBorrow] at st)
    obtain ⟨test,tail⟩ := settle_guard 721 1 lean_farms_721 lean_farms_722 lean_farms_724 callers _ st
    refine ⟨hi,?_,_,?_,?_,?_,?_,?_,?_,tail⟩
    · simpa [borrow,noBorrow,Spec.set] using test
    · simp [borrow,noBorrow,Spec.set]
    all_goals first | rfl | exact ⟨rfl,rfl,rfl,rfl,rfl⟩
end FarmAudit.Guard
