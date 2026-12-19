import FarmAudit.StakeInputs
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

abbrev stakeAddr (s : SvmState) := entry s 1 + 160
abbrev totalAddr (s : SvmState) := entry s 0 + 224

structure StakeWritten (s : SvmState) (m : Mach) : Prop where
  caller : m.frames.map Frame.ret = [126]
  stakeZero : m.env.readU64 (stakeAddr s) = 0
  total : m.env.readU64 (totalAddr s) = s.readU64 (totalAddr s) - s.readU64 (stakeAddr s)
  amount : m.reg 3 = s.readU64 (stakeAddr s)
  saved : ∃ e, InputAgrees s e ∧ ExitLocals s e (m.reg 6) (m.reg 7) (m.reg 8) (m.reg 9) (m.reg 10) ∧
    m.reg 1 = (e.readU8 (entry s 0 + 96)).toUInt64 ∧ m.reg 4 = (e.readU8 (entry s 5 + 132)).toUInt64 ∧
    m.env = (e.writeU64 (totalAddr s) (s.readU64 (totalAddr s) - s.readU64 (stakeAddr s))).writeU64 (stakeAddr s) 0

theorem start_after_stake_writes (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) (inv : LeanFarms.Inv pid c) :
    ∃ n m, Run n (start lean_farms s) m ∧ m.pc = 552 ∧ StakeWritten s m := by
  obtain ⟨_,⟨r,k,fs,e⟩,path,pc,zero,stack,agree,loc⟩ := start_after_position machine loads call
  change k = 539 at pc
  subst k
  change r 0 = 0 at zero
  change ExitLocals s e (r 6) (r 7) (r 8) (r 9) (r 10) at loc
  have posRegion : InRegion (entry s 1) := (machine.laid.2 1 (Nat.le_of_lt (call.full 1 (by decide)).1)).1
  have farmRegion : InRegion (entry s 0) := (machine.laid.2 0 (Nat.zero_le _)).1
  let stake := s.readU64 (stakeAddr s)
  let total := s.readU64 (totalAddr s)
  have hs : e.readU64 (stakeAddr s) = stake := record_word agree posRegion 160 (by decide)
  have ht : e.readU64 (totalAddr s) = total := record_word agree farmRegion 224 (by decide)
  have le := amount_le_total machine loads call inv agree
  change e.readU64 (stakeAddr s) ≤ e.readU64 (totalAddr s) at le
  rw [hs,ht] at le
  let a := set r 1 (r 0)
  have p1 : Run _ _ ⟨a,540,fs,e⟩ := path.snoc (movReg _ _ _ r _ _ lean_farms_539)
  have z : a 1 = 0 := zero
  have p2 : Run _ _ ⟨a,541,fs,e⟩ := p1.snoc (by simp only [step,lean_farms_540,Src.get,z]; rfl)
  let b := set a 3 stake
  have p3 : Run _ _ ⟨b,542,fs,e⟩ := p2.snoc (loadWord _ _ _ _ _ _ a fs e lean_farms_541 (congrArg (· + 160) loc.posPtr) hs)
  let c := set b 1 (e.readU8 (b 6 + 96)).toUInt64
  have p4 : Run _ _ ⟨c,543,fs,e⟩ := p3.snoc (by simp only [step,lean_farms_542]; rfl)
  let d := set c 2 total
  have p5 : Run _ _ ⟨d,544,fs,e⟩ := p4.snoc (loadWord _ _ _ _ _ _ c fs e lean_farms_543 (congrArg (· + 224) loc.farmPtr) ht)
  let v := set d 4 (e.readU8 (d 9 + 132)).toUInt64
  have p6 : Run _ _ ⟨v,545,fs,e⟩ := p5.snoc (by simp only [step,lean_farms_544]; rfl)
  have yes : jumpTaken 176 (v 3) (v 2) = true := decide_eq_true le
  have p7 : Run _ _ ⟨v,549,fs,e⟩ := p6.snoc (by simp only [step,lean_farms_545,Src.get,ite_true,yes])
  let w := set v 2 (total - stake)
  have p8 : Run _ _ ⟨w,550,fs,e⟩ := p7.snoc (by simp only [step,lean_farms_549]; rfl)
  let pre := e.writeU64 (totalAddr s) (total - stake)
  have p9 : Run _ _ ⟨w,551,fs,pre⟩ := p8.snoc (storeWord _ _ _ _ _ _ w _ _ lean_farms_550 (congrArg (· + 224) loc.farmPtr) rfl)
  let post := pre.writeU64 (stakeAddr s) 0
  have p10 : Run _ _ ⟨w,552,fs,post⟩ := p9.snoc (by
    simp only [step,lean_farms_551]
    change Out.running ⟨w,552,fs,pre.writeU64 (w 7+160) 0⟩ = _
    rw [show w 7 = entry s 1 from loc.posPtr])
  have gap := LeanFarms.entry_apart machine.laid (i := 0) (j := 1) (by decide)
    (Nat.le_of_lt (call.full 1 (by decide)).1) (call.full 0 (by decide))
  have apart : Far (totalAddr s) 8 (stakeAddr s) 8 := by
    obtain ⟨_,hi0⟩ := farmRegion
    obtain ⟨_,hi1⟩ := posRegion
    unfold Far totalAddr stakeAddr
    simp only [UInt64.toNat_add,show (224 : UInt64).toNat = 224 by decide,show (160 : UInt64).toNat = 160 by decide]
    change (((entry s 0).toNat+224) % (2^64) + 8 ≤ ((entry s 1).toNat+160) % (2^64) ∨ _) ∧ _ ∧ _
    refine ⟨Or.inl (by omega),?_,?_⟩ <;> omega
  have totalPost : post.readU64 (totalAddr s) = total - stake :=
    (r64_w64_far apart).trans (Kit.readU64_writeU64_same _ _ _)
  refine ⟨_,_,p10,rfl,stack,Kit.readU64_writeU64_same _ _ _,totalPost,rfl,e,agree,loc,?_,?_,rfl⟩
  · change (e.readU8 (r 6 + 96)).toUInt64 = _
    rw [loc.farmPtr]
  · change (e.readU8 (r 9 + 132)).toUInt64 = _
    rw [loc.mintPtr]
end FarmAudit
