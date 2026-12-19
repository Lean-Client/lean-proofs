import FarmAudit.ReturnContext
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser

abbrev oldHi (s : SvmState) := s.readU64 (entry s 0+216)
abbrev oldLo (s : SvmState) := s.readU64 (entry s 0+208)
abbrev whole (s : SvmState) := emissionWord s / farmTotal s
abbrev highWord (s : SvmState) := oldHi s + whole s
abbrev room (s : SvmState) := (0xffffffffffffffff : UInt64) - oldLo s

structure SavedRegs (r u : Nat → UInt64) : Prop where
  six : u 6 = r 6
  seven : u 7 = r 7
  eight : u 8 = r 8
  nine : u 9 = r 9
  ten : u 10 = r 10

private theorem bad1106 (r : Nat → UInt64) (ret : fs.map Frame.ret = [147])
    (h : Halts lean_farms.insns ⟨r,1106,fs,e⟩ (.exit 0 after)) : False := by
  cases fs with
  | nil => cases ret
  | cons f fs =>
    obtain ⟨rt,tail⟩ := List.cons.inj ret
    obtain rfl := List.map_eq_nil_iff.mp tail
    iterate 3 (rw [halts_iff] at h; simp [step,Spec.set,rt] at h)

theorem add_guard_exact (x y : UInt64) (ok : x ≤ x + y) : (x+y).toNat = x.toNat + y.toNat := by
  have bound := UInt64.le_iff_toNat_le.mp ok
  rw [UInt64.toNat_add] at bound ⊢
  have := x.toNat_lt
  have := y.toNat_lt
  omega

theorem checked_jump (pc : Nat) (instr : lean_farms.insns.getD pc .bad = .jmp true 0x20 0 (.reg 5) 1106)
    (r : Nat → UInt64) (ret : fs.map Frame.ret = [147])
    (h : Halts lean_farms.insns ⟨r,pc,fs,e⟩ (.exit 0 after)) :
    r 0 ≤ r 5 ∧ Halts lean_farms.insns ⟨r,pc+1,fs,e⟩ (.exit 0 after) := by
  rw [halts_iff] at h
  by_cases gt : r 0 > r 5
  · have test : jumpTaken 32 (r 0) (r 5) = true := decide_eq_true gt
    simp only [step,instr,Src.get,ite_true,test] at h
    exact False.elim (bad1106 r ret h)
  · have test : jumpTaken 32 (r 0) (r 5) = false := decide_eq_false gt
    simp only [step,instr,Src.get,ite_true,test,Bool.false_eq_true,ite_false] at h
    exact ⟨UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_gt (fun n => gt (UInt64.lt_iff_toNat_lt.mpr n))),h⟩

theorem quotient_882 (r : Nat → UInt64) (ctx : BeforeAccrue s r fs e) (zero : r 0 = 0)
    (fz : e.readU64 0x200001f60 = z) (em : e.readU64 0x200001e98 = emissionWord s)
    (nz : farmTotal s ≠ 0) (h : Halts lean_farms.insns ⟨r,871,fs,e⟩ o) :
    ∃ u, u 1 = whole s ∧ SavedRegs r u ∧
      Halts lean_farms.insns ⟨u,882,fs,e.writeU64 0x200001e90 z⟩ o := by
  have tot : (e.writeU64 0x200001e90 z).readU64 0x200001ea8 = farmTotal s :=
    (r64_w64_far (by unfold Far; decide)).trans ctx.total
  have emitted : (e.writeU64 0x200001e90 z).readU64 0x200001e98 = emissionWord s :=
    (r64_w64_far (by unfold Far; decide)).trans em
  iterate 10 (rw [halts_iff] at h; simp [step,Src.get,alu64,jumpTaken,load,store,Spec.set,zero,ctx.sp,fz,tot,nz,emitted] at h)
  refine ⟨_,?_,?_,h⟩
  · rfl
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩

abbrev spilled (s e : SvmState) (z : UInt64) :=
  ((e.writeU64 0x200001e90 z).writeU64 0x200001ea8 (highWord s)).writeU64 0x200001e98 (room s)

theorem combine_892 (r : Nat → UInt64) (sp : r 10 = 0x200002000) (lo : r 9 = oldLo s)
    (hi : e.readU64 0x200001eb0 = oldHi s) (q : r 1 = whole s) (ret : fs.map Frame.ret = [147])
    (h : Halts lean_farms.insns ⟨r,882,fs,e.writeU64 0x200001e90 z⟩ (.exit 0 after)) :
    ∃ u, u 0 = room s ∧ u 5 = z ∧ SavedRegs r u ∧
      (highWord s).toNat = (oldHi s).toNat + (whole s).toNat ∧
      Halts lean_farms.insns ⟨u,892,fs,spilled s e z⟩ (.exit 0 after) := by
  let a := e.writeU64 0x200001e90 z
  let b := a.writeU64 0x200001ea8 (highWord s)
  have ha : a.readU64 0x200001eb0 = oldHi s := (r64_w64_far (by unfold Far; decide)).trans hi
  have hb : b.readU64 0x200001eb0 = oldHi s := (r64_w64_far (by unfold Far; decide)).trans ha
  have sum : b.readU64 0x200001ea8 = highWord s := Kit.readU64_writeU64_same ..
  have frac : (b.writeU64 0x200001e98 (room s)).readU64 0x200001e90 = z := by
    rw [r64_w64_far (by unfold Far; decide)]
    unfold b; rw [r64_w64_far (by unfold Far; decide)]
    exact Kit.readU64_writeU64_same ..
  dsimp only [a,b,highWord,room] at ha hb sum frac
  iterate 5 (rw [halts_iff] at h; simp [step,Src.get,alu64,Spec.set,load,store,sp,ha,hb,sum,q] at h)
  obtain ⟨bound,tail⟩ := checked_jump 887 lean_farms_887 _ ret h
  have correct := add_guard_exact (oldHi s) (whole s) bound
  iterate 4 (rw [halts_iff] at tail; simp [step,Src.get,alu64,Spec.set,store,load,sp,lo,frac] at tail)
  refine ⟨_,?_,?_,?_,correct,tail⟩
  · rfl
  · rfl
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
end FarmAudit.Guard
