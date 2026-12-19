import FarmAudit.DispatchKinds
namespace FarmAudit.Parser
open LeanSVM Spec Spec.Built FarmSafety
theorem read_opcode {s e : SvmState} (r : Nat → UInt64) (obs : Finishes ⟨r,89,[],e⟩ after)
    (sv : SavedAccounts s e r) (first : e.readU64 0x200000fb8 = entry s 0)
    (ptr : r 9 = entry s (count s)) (len : r 7 = dataLen s)
    (agree : InputAgrees s e) (region : 0x400000000 ≤ (dataPtr s).toNat) :
    ∃ u t, Run 7 ⟨r,89,[],e⟩ ⟨u,99,[],t⟩ ∧ u 1 = (s.mem (dataPtr s)).toUInt64 ∧
      u 7 = dataLen s ∧ u 9 = entry s (count s) ∧ PackInputs s t u ∧ t.readU64 0x200000fc8 = dataPtr s ∧ InputAgrees s t := by
  let x := r 9 + 8
  have hx : x = dataPtr s := congrArg (· + 8) ptr
  let r₁ := set r 0 (r 9)
  let r₂ := set r₁ 0 x
  let e₁ := e.writeU64 (r 10 + 0xffffffffffffffc8) x
  let r₃ := set r₂ 0 (x + r 7)
  let e₂ := e₁.writeU64 (r 10 + 0xffffffffffffffc0) (x + r 7)
  have keep : InputAgrees s e₂ := by
    dsimp only [e₂,e₁]
    rw [sv.sp]
    exact input_spill (input_spill agree _ _ (by decide)) _ _ (by decide)
  have mem : e₂.mem x = s.mem (dataPtr s) := by rw [hx]; exact keep _ region
  have a : Run 1 ⟨r,89,[],e⟩ ⟨r,93,[],e⟩ := by
    apply (Run.zero _).snoc
    have gate : jumpTaken 48 (r 7) 1 = true := by
      change decide (1 ≤ r 7) = true
      apply decide_eq_true
      apply UInt64.le_iff_toNat_le.mpr
      have nz := nonempty r e obs
      have nz' : (r 7).toNat ≠ 0 := fun z => nz (UInt64.toNat_inj.mp z)
      change 1 ≤ _; omega
    simp only [step,lean_farms_89,Src.get,ite_true,gate]
  have b : Run 2 _ ⟨r₁,94,[],e⟩ := a.snoc (by simp only [step,lean_farms_93]; rfl)
  have f : Run 3 _ ⟨r₂,95,[],e⟩ := b.snoc (by simp only [step,lean_farms_94]; rfl)
  have g : Run 4 _ ⟨r₂,96,[],e₁⟩ := f.snoc (by simp only [step,lean_farms_95]; rfl)
  have h : Run 5 _ ⟨r₃,97,[],e₁⟩ := g.snoc (by simp only [step,lean_farms_96]; rfl)
  have k : Run 6 _ ⟨r₃,98,[],e₂⟩ := h.snoc (by simp only [step,lean_farms_97]; rfl)
  let dst := set r₃ 1 (e₂.mem x).toUInt64
  have l : Run 7 _ ⟨dst,99,[],e₂⟩ := k.snoc (by simp only [step,lean_farms_98]; rfl)
  have farWord (a : UInt64) (h0 : Far a 8 0x200000fc0 8) (h1 : Far a 8 0x200000fc8 8) :
      e₂.readU64 a = e.readU64 a := by
    dsimp only [e₂,e₁]
    rw [sv.sp]
    change ((e.writeU64 0x200000fc8 x).writeU64 0x200000fc0 _).readU64 a = _
    rw [r64_w64_far h0,r64_w64_far h1]
  refine ⟨dst,e₂,l,congrArg UInt8.toUInt64 mem,len,ptr,⟨sv.sp,?_,?_,?_,?_,sv.a4,sv.a5,?_,?_,?_⟩,?_,keep⟩
  · exact (farWord _ (by unfold Far; decide) (by unfold Far; decide)).trans first
  · exact (farWord _ (by unfold Far; decide) (by unfold Far; decide)).trans sv.a1
  · exact (farWord _ (by unfold Far; decide) (by unfold Far; decide)).trans sv.a2
  · exact (farWord _ (by unfold Far; decide) (by unfold Far; decide)).trans sv.a3
  · exact (farWord _ (by unfold Far; decide) (by unfold Far; decide)).trans sv.a6
  · exact (farWord _ (by unfold Far; decide) (by unfold Far; decide)).trans sv.a7
  · dsimp only [e₂]; rw [sv.sp]
    change (e₁.writeU64 0x200000fc0 _).readU64 0x200000fc0 = _
    rw [Kit.readU64_writeU64_same,hx,len]

  · dsimp only [e₂,e₁]; rw [sv.sp]
    change ((e.writeU64 0x200000fc8 x).writeU64 0x200000fc0 _).readU64 0x200000fc8 = _
    rw [r64_w64_far (by unfold Far; decide : Far 0x200000fc8 8 0x200000fc0 8),Kit.readU64_writeU64_same,hx]


theorem success_dispatch (s : SvmState) (laid : InputLaidOut s) (obs : Finishes (start lean_farms s) after) :
    (∀ i < 8, Full s i) ∧ ∃ op : FarmOp, s.mem (dataPtr s) = op.tag ∧ dataLen s = op.length ∧
      ∃ n r t, Run n (start lean_farms s) ⟨r,op.body,[],t⟩ ∧ PackInputs s t r ∧
        r 9 = entry s (count s) ∧ t.readU64 0x200000fc8 = dataPtr s ∧ InputAgrees s t ∧ Finishes ⟨r,op.body,[],t⟩ after := by
  have enough := count_of_success s obs
  obtain ⟨_,r,e,setup,first,agree,sv,cursor,num⟩ := setup_eight enough laid
  obtain ⟨_,v,walk,ptr,h6,h8,sp⟩ := remaining_walk _ r [] e num (by decide)
  rw [cursor,skip_input agree laid 8 _ (by omega),show 8 + (count s - 8) = count s by omega] at ptr
  have rg : InRegion (entry s (count s)) := (laid.2 _ (Nat.le_refl _)).1
  have stack := sp.trans sv.sp
  have w : WalkSlots s e v := by
    refine ⟨ptr,stack,?_,?_,?_,?_,?_,h8.trans sv.a4,h6.trans sv.a5,?_,?_⟩
    · rw [ptr]; exact (input_word agree rg 0 (by decide)).trans (by rw [UInt64.add_zero]; rfl)
    · rw [stack]; change e.readU64 0x200000fc0 + 8 = _; rw [sv.base]; rfl
    all_goals rw [stack]
    · exact sv.a1
    · exact sv.a2
    · exact sv.a3
    · exact sv.a6
    · exact sv.a7
  obtain ⟨marks,b,checks,len,b6,b8,b9,b10⟩ := read_markers v e w (finish_tail (run_append setup walk) obs)
    (fun i hi => agree _ ((laid.2 i (by change i ≤ count s; omega)).1.1))
  have sv' : SavedAccounts s e b := ⟨b10.trans stack,sv.base,sv.a1,sv.a2,sv.a3,
    b8.trans (h8.trans sv.a4),b6.trans (h6.trans sv.a5),sv.a6,sv.a7⟩
  have region : 0x400000000 ≤ (dataPtr s).toNat := by
    obtain ⟨lo,hi⟩ := rg
    unfold dataPtr
    rw [UInt64.toNat_add]
    change 0x400000000 ≤ ((entry s (count s)).toNat + 8) % (2^64)
    omega

  have checkedPath := run_append (run_append setup walk) checks
  obtain ⟨u,t,toTag,tag,wl,cur,abi,ix,mem⟩ := read_opcode b (finish_tail checkedPath obs) sv' first (b9.trans ptr) len agree region
  have path := run_append checkedPath toTag
  obtain ⟨op,opByte,opLen,n,next⟩ := classify u t (finish_tail path obs)
  have byte := congrArg UInt64.toUInt8 (tag.symm.trans opByte)
  simp only [UInt8.toUInt8_toUInt64] at byte
  have reached := run_append path next
  exact ⟨fun i hi => ⟨by omega,marks i hi⟩,op,byte,wl.symm.trans opLen,_,u,t,reached,abi,cur,ix,mem,finish_tail reached obs⟩

end FarmAudit.Parser
