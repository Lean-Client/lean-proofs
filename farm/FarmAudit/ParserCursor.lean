import FarmAudit.SuccessfulPrefix
namespace FarmAudit.Parser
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
theorem boot_eight {s : SvmState}
    (enough : 7 < count s) :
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
    have hn := enough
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


theorem count_of_success (s : SvmState) (obs : Finishes (start lean_farms s) after) : 7 < count s := by
  apply Classical.byContradiction
  intro small
  let r := set (set (fun _ => (0 : UInt64)) 1 0x400000000) 10 0x200001000
  let e₁ := s.writeU64 0x200000fc0 0x400000000
  let n := s.readU64 0x400000000
  let r₁ := set r 0 n
  let e₂ := e₁.writeU64 0x200000fc8 n
  have rd : e₁.readU64 0x400000000 = n :=
    r64_w64_far (by unfold Far; decide : Far 0x400000000 8 0x200000fc0 8)
  have a : Run 1 (start lean_farms s) ⟨r,1,[],e₁⟩ :=
    (Run.zero _).snoc (by simp only [start,lean_farms_entry,step,lean_farms_0]; rfl)
  have b : Run 2 (start lean_farms s) ⟨r₁,2,[],e₁⟩ := a.snoc (by
    simp only [step,lean_farms_1]; change Out.running ⟨set r 0 (e₁.readU64 0x400000000),2,[],e₁⟩ = _; rw [rd])
  have sp1 : r₁ 10 = 0x200001000 := rfl
  have f : Run 3 (start lean_farms s) ⟨r₁,3,[],e₂⟩ := by
    have ins := spill 2 0xffffffffffffffc8 r₁ e₁ lean_farms_2
    have hp : r₁ 10 + 0xffffffffffffffc8 = 0x200000fc8 := by rw [sp1]; decide
    have hv : r₁ 0 = n := rfl
    rw [hp,hv] at ins
    exact b.snoc ins
  have gate : jumpTaken 160 (r₁ 0) 8 = true := by
    change decide (n < 8) = true
    exact decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (by change count s < 8; omega))
  have j : Run 4 (start lean_farms s) ⟨r₁,194,[],e₂⟩ := f.snoc (by simp only [step,lean_farms_3,Src.get,ite_true,gate])
  let v := set r₁ 0 0xb00000000
  have last : Run 5 (start lean_farms s) ⟨v,196,[],e₂⟩ := j.snoc (by simp only [step,lean_farms_194]; rfl)
  exact different_exit (finish_tail last obs) (n := 1) (code := 0xb00000000) (s := e₂)
    (by simp only [runI,step,lean_farms_196]; rfl) (by decide)

open Spec LeanSVM Spec.Built FarmSafety

private theorem save_word {pc : Nat} (r : Nat → UInt64) (e : SvmState) (a off v : UInt64)
    (site : lean_farms.insns.getD pc .bad = .store 8 10 (.reg 0) off)
    (addr : r 10 + off = a) (val : r 0 = v) :
    step lean_farms.insns ⟨r,pc,[],e⟩ = .running ⟨r,pc+1,[],e.writeU64 a v⟩ := by
  simp only [step,site]
  change Out.running ⟨r,pc+1,[],e.writeU64 (r 10 + off) (r 0)⟩ = _
  rw [addr,val]

private theorem move {pc dst src : Nat} (r : Nat → UInt64) (e : SvmState)
    (site : lean_farms.insns.getD pc .bad = .alu true 0xb0 dst (.reg src)) :
    step lean_farms.insns ⟨r,pc,[],e⟩ = .running ⟨set r dst (r src),pc+1,[],e⟩ := by
  simp only [step,site]; rfl

/-- From the standard entry to the loop header, with all spill slots established. -/
theorem setup_eight {s : SvmState}
    (enough : 7 < count s) (laid : InputLaidOut s) :
    ∃ k r e, Run k (start lean_farms s) ⟨r,35,[],e⟩ ∧ e.readU64 0x200000fb8 = entry s 0 ∧ InputAgrees s e ∧
      SavedAccounts s e r ∧ r 9 = entry s 8 ∧ (r 7).toNat = count s - 8 := by
  obtain ⟨r0,e0,path0,ptr0,sp0,base,countWord,firstWord,mem0⟩ := boot_eight enough
  obtain ⟨_,v0,run0,value0,six0,_,eight0,_,top0⟩ := invoke_cursor lean_farms_8 r0 [] e0 (by decide)
  have ret0 := run_append path0 run0
  have val0 : v0 0 = entry s 1 := value0.trans ((congrArg (nextAcc e0) ptr0).trans (advance_input mem0 laid (by omega)))
  have spv0 : v0 10 = 0x200001000 := top0.trans sp0
  let e1 := e0.writeU64 0x200000f98 (entry s 1)
  have store1 : Run _ _ ⟨v0,10,[],e1⟩ := ret0.snoc (save_word v0 e0 0x200000f98 0xffffffffffffff98 _ lean_farms_9 (by rw [spv0]; decide) val0)
  have mem1 : InputAgrees s e1 := input_spill mem0 _ _ (by decide)
  let r1 := set v0 1 (v0 0)
  have path1 : Run _ _ ⟨r1,11,[],e1⟩ := store1.snoc (move v0 e1 lean_farms_10)
  have ptr1 : r1 1 = entry s 1 := val0
  obtain ⟨_,v1,run1,value1,six1,_,eight1,_,top1⟩ := invoke_cursor lean_farms_11 r1 [] e1 (by decide)
  have ret1 := run_append path1 run1
  have val1 : v1 0 = entry s 2 := value1.trans ((congrArg (nextAcc e1) ptr1).trans (advance_input mem1 laid (by omega)))
  have spv1 : v1 10 = 0x200001000 := top1.trans spv0
  let e2 := e1.writeU64 0x200000fa0 (entry s 2)
  have store2 : Run _ _ ⟨v1,13,[],e2⟩ := ret1.snoc (save_word v1 e1 0x200000fa0 0xffffffffffffffa0 _ lean_farms_12 (by rw [spv1]; decide) val1)
  have mem2 : InputAgrees s e2 := input_spill mem1 _ _ (by decide)
  let r2 := set v1 1 (v1 0)
  have path2 : Run _ _ ⟨r2,14,[],e2⟩ := store2.snoc (move v1 e2 lean_farms_13)
  have ptr2 : r2 1 = entry s 2 := val1
  obtain ⟨_,v2,run2,value2,six2,_,eight2,_,top2⟩ := invoke_cursor lean_farms_14 r2 [] e2 (by decide)
  have ret2 := run_append path2 run2
  have val2 : v2 0 = entry s 3 := value2.trans ((congrArg (nextAcc e2) ptr2).trans (advance_input mem2 laid (by omega)))
  have spv2 : v2 10 = 0x200001000 := top2.trans spv1
  let e3 := e2.writeU64 0x200000fb0 (entry s 3)
  have store3 : Run _ _ ⟨v2,16,[],e3⟩ := ret2.snoc (save_word v2 e2 0x200000fb0 0xffffffffffffffb0 _ lean_farms_15 (by rw [spv2]; decide) val2)
  have mem3 : InputAgrees s e3 := input_spill mem2 _ _ (by decide)
  let r3 := set v2 1 (v2 0)
  have path3 : Run _ _ ⟨r3,17,[],e3⟩ := store3.snoc (move v2 e3 lean_farms_16)
  have ptr3 : r3 1 = entry s 3 := val2
  obtain ⟨_,v3,run3,value3,six3,_,eight3,_,top3⟩ := invoke_cursor lean_farms_17 r3 [] e3 (by decide)
  have ret3 := run_append path3 run3
  have val3 : v3 0 = entry s 4 := value3.trans ((congrArg (nextAcc e3) ptr3).trans (advance_input mem3 laid (by omega)))
  have spv3 : v3 10 = 0x200001000 := top3.trans spv2
  let hold4 := set v3 8 (v3 0)
  have holdPath4 : Run _ _ ⟨hold4,19,[],e3⟩ := ret3.snoc (move v3 e3 lean_farms_18)
  let r4 := set hold4 1 (hold4 8)
  have path4 : Run _ _ ⟨r4,20,[],e3⟩ := holdPath4.snoc (move hold4 e3 lean_farms_19)
  have ptr4 : r4 1 = entry s 4 := val3
  obtain ⟨_,v4,run4,value4,six4,_,eight4,_,top4⟩ := invoke_cursor lean_farms_20 r4 [] e3 (by decide)
  have ret4 := run_append path4 run4
  have val4 : v4 0 = entry s 5 := value4.trans ((congrArg (nextAcc e3) ptr4).trans (advance_input mem3 laid (by omega)))
  have spv4 : v4 10 = 0x200001000 := top4.trans spv3
  have keep8_4 : v4 8 = entry s 4 := eight4.trans val3
  let hold5 := set v4 6 (v4 0)
  have holdPath5 : Run _ _ ⟨hold5,22,[],e3⟩ := ret4.snoc (move v4 e3 lean_farms_21)
  let r5 := set hold5 1 (hold5 6)
  have path5 : Run _ _ ⟨r5,23,[],e3⟩ := holdPath5.snoc (move hold5 e3 lean_farms_22)
  have ptr5 : r5 1 = entry s 5 := val4
  obtain ⟨_,v5,run5,value5,six5,_,eight5,_,top5⟩ := invoke_cursor lean_farms_23 r5 [] e3 (by decide)
  have ret5 := run_append path5 run5
  have val5 : v5 0 = entry s 6 := value5.trans ((congrArg (nextAcc e3) ptr5).trans (advance_input mem3 laid (by omega)))
  have spv5 : v5 10 = 0x200001000 := top5.trans spv4
  have keep8_5 : v5 8 = entry s 4 := eight5.trans keep8_4
  have keep6_5 : v5 6 = entry s 5 := six5.trans val4
  let e6 := e3.writeU64 0x200000fa8 (entry s 6)
  have store6 : Run _ _ ⟨v5,25,[],e6⟩ := ret5.snoc (save_word v5 e3 0x200000fa8 0xffffffffffffffa8 _ lean_farms_24 (by rw [spv5]; decide) val5)
  have mem6 : InputAgrees s e6 := input_spill mem3 _ _ (by decide)
  let r6 := set v5 1 (v5 0)
  have path6 : Run _ _ ⟨r6,26,[],e6⟩ := store6.snoc (move v5 e6 lean_farms_25)
  have ptr6 : r6 1 = entry s 6 := val5
  obtain ⟨_,v6,run6,value6,six6,_,eight6,_,top6⟩ := invoke_cursor lean_farms_26 r6 [] e6 (by decide)
  have ret6 := run_append path6 run6
  have val6 : v6 0 = entry s 7 := value6.trans ((congrArg (nextAcc e6) ptr6).trans (advance_input mem6 laid (by omega)))
  have spv6 : v6 10 = 0x200001000 := top6.trans spv5
  have keep8_6 : v6 8 = entry s 4 := eight6.trans keep8_5
  have keep6_6 : v6 6 = entry s 5 := six6.trans keep6_5
  let e7 := e6.writeU64 0x200000f90 (entry s 7)
  have store7 : Run _ _ ⟨v6,28,[],e7⟩ := ret6.snoc (save_word v6 e6 0x200000f90 0xffffffffffffff90 _ lean_farms_27 (by rw [spv6]; decide) val6)
  have mem7 : InputAgrees s e7 := input_spill mem6 _ _ (by decide)
  let r7 := set v6 1 (v6 0)
  have path7 : Run _ _ ⟨r7,29,[],e7⟩ := store7.snoc (move v6 e7 lean_farms_28)
  have ptr7 : r7 1 = entry s 7 := val6
  obtain ⟨_,v7,run7,value7,six7,_,eight7,_,top7⟩ := invoke_cursor lean_farms_29 r7 [] e7 (by decide)
  have ret7 := run_append path7 run7
  have val7 : v7 0 = entry s 8 := value7.trans ((congrArg (nextAcc e7) ptr7).trans (advance_input mem7 laid (by omega)))
  have spv7 : v7 10 = 0x200001000 := top7.trans spv6
  have keep8_7 : v7 8 = entry s 4 := eight7.trans keep8_6
  have keep6_7 : v7 6 = entry s 5 := six7.trans keep6_6
  have first : e7.readU64 0x200000fb8 = entry s 0 := by
    dsimp only [e7]
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000fb8 8 0x200000f90 8)]
    dsimp only [e6]
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000fb8 8 0x200000fa8 8)]
    dsimp only [e3]
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000fb8 8 0x200000fb0 8)]
    dsimp only [e2]
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000fb8 8 0x200000fa0 8)]
    dsimp only [e1]
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000fb8 8 0x200000f98 8)]
    exact firstWord
  have w0 : e7.readU64 0x200000fc0 = 0x400000000 := by
    dsimp only [e7]
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000fc0 8 0x200000f90 8)]
    dsimp only [e6]
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000fc0 8 0x200000fa8 8)]
    dsimp only [e3]
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000fc0 8 0x200000fb0 8)]
    dsimp only [e2]
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000fc0 8 0x200000fa0 8)]
    dsimp only [e1]
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000fc0 8 0x200000f98 8)]
    exact base
  have w9 : e7.readU64 0x200000fc8 = s.readU64 0x400000000 := by
    dsimp only [e7]
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000fc8 8 0x200000f90 8)]
    dsimp only [e6]
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000fc8 8 0x200000fa8 8)]
    dsimp only [e3]
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000fc8 8 0x200000fb0 8)]
    dsimp only [e2]
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000fc8 8 0x200000fa0 8)]
    dsimp only [e1]
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000fc8 8 0x200000f98 8)]
    exact countWord
  have w1 : e7.readU64 0x200000f98 = entry s 1 := by
    dsimp only [e7]
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000f98 8 0x200000f90 8)]
    dsimp only [e6]
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000f98 8 0x200000fa8 8)]
    dsimp only [e3]
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000f98 8 0x200000fb0 8)]
    dsimp only [e2]
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000f98 8 0x200000fa0 8)]
    dsimp only [e1]
    exact Kit.readU64_writeU64_same _ _ _
  have w2 : e7.readU64 0x200000fa0 = entry s 2 := by
    dsimp only [e7]
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000fa0 8 0x200000f90 8)]
    dsimp only [e6]
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000fa0 8 0x200000fa8 8)]
    dsimp only [e3]
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000fa0 8 0x200000fb0 8)]
    dsimp only [e2]
    exact Kit.readU64_writeU64_same _ _ _
  have w3 : e7.readU64 0x200000fb0 = entry s 3 := by
    dsimp only [e7]
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000fb0 8 0x200000f90 8)]
    dsimp only [e6]
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000fb0 8 0x200000fa8 8)]
    dsimp only [e3]
    exact Kit.readU64_writeU64_same _ _ _
  have w6 : e7.readU64 0x200000fa8 = entry s 6 := by
    dsimp only [e7]
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000fa8 8 0x200000f90 8)]
    dsimp only [e6]
    exact Kit.readU64_writeU64_same _ _ _
  have w7 : e7.readU64 0x200000f90 = entry s 7 := by
    dsimp only [e7]
    exact Kit.readU64_writeU64_same _ _ _
  let u := set v7 1 (v7 0)
  have p30 : Run _ _ ⟨u,31,[],e7⟩ := ret7.snoc (move v7 e7 lean_farms_30)
  let x := set u 2 (s.readU64 0x400000000)
  have p31 : Run _ _ ⟨x,32,[],e7⟩ := p30.snoc (by
    simp only [step,lean_farms_31]
    change Out.running ⟨set u 2 (e7.readU64 (u 10 + 0xffffffffffffffc8)),32,[],e7⟩ = _
    have hx : u 10 = 0x200001000 := spv7
    rw [hx,show (0x200001000 : UInt64) + 0xffffffffffffffc8 = 0x200000fc8 by decide,w9])
  let y := set x 2 (x 2 + 0xfffffffffffffff8)
  have p32 : Run _ _ ⟨y,33,[],e7⟩ := p31.snoc (by simp only [step,lean_farms_32]; rfl)
  let z := set y 9 (y 1)
  have p33 : Run _ _ ⟨z,34,[],e7⟩ := p32.snoc (move y e7 lean_farms_33)
  let endReg := set z 7 (z 2)
  have p34 : Run _ _ ⟨endReg,35,[],e7⟩ := p33.snoc (move z e7 lean_farms_34)
  refine ⟨_,endReg,e7,p34,first,mem7,⟨spv7,w0,w1,w2,w3,keep8_7,keep6_7,w6,w7⟩,val7,?_⟩
  change (s.readU64 0x400000000 + 0xfffffffffffffff8).toNat = count s - 8
  rw [UInt64.toNat_add]
  change (count s + 18446744073709551608) % (2^64) = count s - 8
  have bound : count s < 2^64 := (s.readU64 0x400000000).toNat_lt
  omega

end FarmAudit.Parser
