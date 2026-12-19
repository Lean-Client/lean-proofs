import FarmAudit.SettleDivision
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser
private theorem reward_guard (pc src : Nat) (instr : lean_farms.insns.getD pc .bad = .jmp true 0xb0 src (.reg 1) dest)
    (err : lean_farms.insns.getD (pc+1) .bad = .lddw 1 0x1800000000)
    (br : lean_farms.insns.getD (pc+1+2) .bad = .ja 772) (callers : CallerStack fs)
    (r : Nat → UInt64) (h : Halts lean_farms.insns ⟨r,pc,fs,e⟩ (.exit 0 after)) :
    r src ≤ r 1 ∧ Halts lean_farms.insns ⟨r,dest,fs,e⟩ (.exit 0 after) := by
  rw [halts_iff] at h
  by_cases pass : r src ≤ r 1
  · have yes : jumpTaken 176 (r src) (r 1) = true := decide_eq_true pass
    simp only [step,instr,Src.get,ite_true,yes] at h
    exact ⟨pass,h⟩
  · have no : jumpTaken 176 (r src) (r 1) = false := decide_eq_false pass
    simp only [step,instr,Src.get,ite_true,no,Bool.false_eq_true,ite_false] at h
    exact False.elim (no_error_block _ err br callers r h)

theorem reward_from_entry (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 2)
    (ok : (ofBuild lean_farms).run s after) :
    ∃ m : Mach, m.pc ∈ [903,976,1039,1100] ∧ m.reg 0 = 0 ∧
      (m.env.readU64 (settleOutput m.pc)).toNat = LeanFarms.dueAt s (entry s 0) (entry s 1) s.slot.toNat ∧
      Finishes m after := by
  obtain ⟨r,f,fs,e,rt,stack,_,den,out,sp,fsp,buffer,due,h⟩ := due_work_from_entry hm ld tag ok
  obtain ⟨outer,g,rfl,member,gr⟩ := stack
  have callers : CallerStack [outer,g] := ⟨outer,g,rfl,member,gr⟩
  have ptr := buffer outer.ret rfl
  obtain ⟨z,t,hz,read,u,u0,u6,u7,u8,_,u10,hh⟩ := division667 r rfl den out sp h
  rw [rt] at hh
  have usp := u10.trans fsp
  iterate 3 (rw [halts_iff] at hh; simp [step,Src.get,jumpTaken,alu64,load,Spec.set,u0,usp,read,u7] at hh)
  obtain ⟨test,tail⟩ := reward_guard 760 7 lean_farms_760 lean_farms_761 lean_farms_763 callers _ hh
  have sum : (z + f.r7).toNat = f.r7.toNat + z.toNat := by
    have le : f.r7 ≤ z + f.r7 := u7 ▸ test
    rw [UInt64.add_comm] at le ⊢
    exact add_guard_exact _ _ le
  rw [halts_iff] at tail; simp [step,Src.get,alu64,Spec.set,u8] at tail
  obtain ⟨test2,done_⟩ := reward_guard 765 8 lean_farms_765 lean_farms_766 lean_farms_768 callers _ tail
  let pay := (z + f.r7) + f.r8
  have exactPay : pay.toNat = LeanFarms.dueAt s (entry s 0) (entry s 1) s.slot.toNat := by
    have le : f.r8 ≤ pay := u8 ▸ test2
    unfold pay at le ⊢
    rw [UInt64.add_comm _ f.r8] at le ⊢
    rw [add_guard_exact _ _ le,sum,hz]
    rw [LeanFarms.accS_eq] at due
    exact due
  iterate 3 (rw [halts_iff] at done_; simp [step,Src.get,alu64,store,Spec.set,u6,ptr] at done_)
  obtain ⟨_,fin⟩ := halts_run done_
  refine ⟨_,member,?_,?_,_,fin⟩
  · rfl
  · change ((t.writeU64 (settleOutput outer.ret) pay).readU64 (settleOutput outer.ret)).toNat = _
    rw [Kit.readU64_writeU64_same]; exact exactPay
end FarmAudit.Guard
