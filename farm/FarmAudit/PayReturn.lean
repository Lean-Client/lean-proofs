import FarmAudit.PayWork
namespace FarmAudit.Guard.Pay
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

def saved (r : Nat → UInt64) (pc : Nat) : Frame := ⟨r 6,r 7,r 8,r 9,r 10,pc⟩

def Returned (s after : SvmState) : Prop :=
  ∃ (r : Nat → UInt64) (pc : Nat) (g : Frame) (e : SvmState) (lo hi : UInt64), pc ∈ [903,976,1039,1100] ∧ g.ret = 147 ∧ r 0 = 0 ∧
    (e.readU64 (settleOutput pc)).toNat = owed s ∧ Caller s pc lo hi (saved r pc) e ∧
    limbValue lo hi = sourceAccumulator s ∧ InputAgrees s e ∧ e.cpiHandler = s.cpiHandler ∧
    Halts lean_farms.insns ⟨r,pc,[g],e⟩ (.exit 0 after)

private theorem keep (c : Caller s pc lo hi f e)
    (addr : a ∈ ([0x200002ff8,0x200003ff8,0x200001f60,0x200001fd0] : List UInt64)) :
    Caller s pc lo hi f (e.writeU64 a v) := by
  have away (x : UInt64) (hx : x ∈ ([0x200001e88,0x200001e90,0x200001ea8,0x200001eb0,0x200001ec0,0x200001ea0] : List UInt64)) :
      (e.writeU64 a v).readU64 x = e.readU64 x := by
    apply r64_w64_far
    simp only [List.mem_cons,List.not_mem_nil,or_false] at addr hx
    rcases hx with h|h|h|h|h|h <;> subst x <;> rcases addr with h|h|h|h <;> subst a <;> decide
  refine ⟨c.sp,c.farm,c.pos,c.prior,c.wire.write ?_,?_,?_,?_⟩
  · intro i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at addr
    rcases addr with h|h|h|h <;> subst a <;> cases i <;> decide
  · simpa only [lowAt,away 0x200001e88 (by decide),away 0x200001e90 (by decide)] using c.loEq
  · simpa only [highAt,away 0x200001ea8 (by decide),away 0x200001e88 (by decide),away 0x200001eb0 (by decide)] using c.hiEq
  · simpa only [lastAt,away 0x200001ec0 (by decide),away 0x200001ea0 (by decide)] using c.last

theorem returned_from_entry (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 2)
    (ok : (ofBuild lean_farms).run s after) : Returned s after := by
  obtain ⟨r,f,fs,e,origin,ag,handler,rt,stack,_,den,out,sp,fsp,buffer,due,h⟩ := due_work_from_entry hm ld tag ok
  obtain ⟨outer,g,rfl,member,gr⟩ := stack
  obtain ⟨k,j,lo,hi,eq,caller,value⟩ := origin
  cases eq
  have callers : CallerStack [outer,g] := ⟨outer,g,rfl,member,gr⟩
  have ptr := buffer outer.ret rfl
  obtain ⟨z,t,hz,read,shape,u,u0,u6,u7,u8,_,u10,hh⟩ := division667 r rfl den out sp h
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
  have kept : Caller s outer.ret lo hi outer t ∧ InputAgrees s t ∧ t.cpiHandler = s.cpiHandler := by
    rcases shape with rfl|rfl
    · exact ⟨keep caller (by decide),input_spill ag _ _ (by decide),handler⟩
    · exact ⟨keep (keep caller (by decide)) (by decide),input_spill (input_spill ag _ _ (by decide)) _ _ (by decide),handler⟩
  refine ⟨_,outer.ret,g,t.writeU64 (settleOutput outer.ret) pay,lo,hi,member,gr,?_,?_,?_,value,?_,kept.2.2,done_⟩
  · rfl
  · change ((t.writeU64 (settleOutput outer.ret) pay).readU64 (settleOutput outer.ret)).toNat = _
    rw [Kit.readU64_writeU64_same]; exact exactPay
  · apply keep kept.1
    unfold settleOutput; split <;> decide
  · apply input_spill kept.2.1
    unfold settleOutput; split <;> decide

end FarmAudit.Guard.Pay
