import FarmAudit.WalkLoop

namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

def InputAgrees (s e : SvmState) : Prop :=
  ∀ x : UInt64, 0x400000000 ≤ x.toNat → e.mem x = s.mem x

theorem input_spill (h : InputAgrees s e) (a v : UInt64) (low : a.toNat + 8 ≤ 0x400000000) :
    InputAgrees s (e.writeU64 a v) := by
  intro x hx
  rw [mem_w64_far]
  · exact h x hx
  · intro j hj eq
    have he := congrArg UInt64.toNat eq
    rw [UInt64.toNat_add,UInt64.toNat_ofNat'] at he
    omega

private theorem above (rg : InRegion p) (k : UInt64) (small : k.toNat < 128) :
    0x400000000 ≤ (p+k).toNat := by
  obtain ⟨lo,hi⟩ := rg
  rw [UInt64.toNat_add]
  omega

theorem input_word (h : InputAgrees s e) (rg : InRegion p) (off : UInt64) (small : off.toNat ≤ 80) :
    e.readU64 (p+off) = s.readU64 (p+off) := by
  apply Kit.readU64_congr
  intro k hk
  rw [UInt64.add_assoc]
  apply h
  apply above rg
  have bound := UInt64.lt_iff_toNat_lt.mp hk
  change k.toNat < 8 at bound
  rw [UInt64.toNat_add]
  omega

theorem advance_input (h : InputAgrees s e) (laid : InputLaidOut s) (hi : i ≤ count s) :
    nextAcc e (entry s i) = entry s (i+1) := by
  have rg : InRegion (entry s i) := (laid.2 i hi).1
  rw [LeanFarms.entry_succ]
  have byte : e.readU8 (entry s i) = s.readU8 (entry s i) := h _ rg.1
  simp only [nextAcc,byte,input_word h rg 80 (by decide)]

theorem skip_input (h : InputAgrees s e) (laid : InputLaidOut s)
    (i n : Nat) (bound : i + n ≤ count s) :
    skipV e (entry s i) n = entry s (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [skipV,advance_input h laid (by omega)]
    exact (ih (i+1) (by omega)).trans (congrArg (entry s) (by omega))

structure SavedAccounts (s e : SvmState) (r : Nat → UInt64) : Prop where
  sp : r 10 = 0x200001000
  base : e.readU64 0x200000fc0 = 0x400000000
  a1 : e.readU64 0x200000f98 = entry s 1
  a2 : e.readU64 0x200000fa0 = entry s 2
  a3 : e.readU64 0x200000fb0 = entry s 3
  a4 : r 8 = entry s 4
  a5 : r 6 = entry s 5
  a6 : e.readU64 0x200000fa8 = entry s 6
  a7 : e.readU64 0x200000f90 = entry s 7

theorem loop_to_handler {pid p d : Key} {c : Chain}
    (call : ExitCall LeanFarms.adapter pid c s p d) (laid : InputLaidOut s)
    (h : InputAgrees s e) (saved : SavedAccounts s e r) (cursor : r 9 = entry s 8)
    (num : (r 7).toNat = count s - 8) (room : fs.length + 1 < 64) :
    ∃ k m, Run k ⟨r,35,fs,e⟩ m ∧ m.pc = 502 ∧ m.frames.head?.map Frame.ret = some 126 := by
  have enough : 7 < count s := (call.full 7 (by decide)).1
  obtain ⟨k,v,walk,ptr,h6,h8,sp⟩ := remaining_walk _ r fs e num room
  rw [cursor,skip_input h laid 8 _ (by omega),show 8 + (count s - 8) = count s by omega] at ptr
  have rg : InRegion (entry s (count s)) := (laid.2 _ (Nat.le_refl _)).1
  have stack := sp.trans saved.sp
  have w : WalkSlots s e v := by
    refine ⟨ptr,stack,?_,?_,?_,?_,?_,h8.trans saved.a4,h6.trans saved.a5,?_,?_⟩
    · rw [ptr]; exact input_word h rg 0 (by decide) |>.trans (by rw [UInt64.add_zero]; rfl)
    · rw [stack]; change e.readU64 0x200000fc0 + 8 = _; rw [saved.base]; rfl
    all_goals rw [stack]
    · exact saved.a1
    · exact saved.a2
    · exact saved.a3
    · exact saved.a6
    · exact saved.a7
  have tag : 0x400000000 ≤ (dataPtr s).toNat := above rg 8 (by decide)
  obtain ⟨m,tail,pc,ret⟩ := exit_from_walk call v fs e w
    (fun i hi => h _ ((laid.2 i (by change i ≤ count s; omega)).1.1)) tag (h _ tag) room
  exact ⟨_,m,run_append walk tail,pc,ret⟩

end FarmAudit
