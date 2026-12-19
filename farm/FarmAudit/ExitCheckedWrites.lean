import FarmAudit.ClaimP4Reduction
namespace FarmAudit.Guard.Exit
open LeanSVM Spec Spec.Built FarmSafety Parser

attribute [local simp] step Src.get alu64 load Spec.set

private theorem stake_checked (r : Nat → UInt64) (f : Frame) (e : SvmState) (ret : f.ret = 126)
    (ok : Finishes ⟨r,541,[f],e⟩ after) :
    e.readU64 (r 7+160) ≤ e.readU64 (r 6+224) := by
  obtain ⟨_,run⟩ := ok
  have h := runI_halts run
  apply Classical.byContradiction
  intro bad
  have reject : jumpTaken 176 (e.readU64 (r 7+160)) (e.readU64 (r 6+224)) = false :=
    decide_eq_false bad
  repeat (rw [halts_iff] at h; simp [*] at h)

theorem writes (hm : Machine s pid) (full : ∀ i < 8, Full s i)
    (h : AtIdentity .exit s e r f) (ok : Finishes ⟨r,541,[f],e⟩ after) :
    s.readU64 (stakeAddr s) ≤ s.readU64 (totalAddr s) ∧
    ∃ u t, Run 8 ⟨r,541,[f],e⟩ ⟨u,552,[f],t⟩ ∧ StakeWritten s ⟨u,552,[f],t⟩ ∧
      t.cpiHandler = s.cpiHandler ∧ Finishes ⟨u,552,[f],t⟩ after := by
  obtain ⟨farm,pos,prog,mint,owner,dest,vault,auth,token⟩ := h.saved
  have loc : ExitLocals s e (r 6) (r 7) (r 8) (r 9) (r 10) :=
    ⟨farm,pos,prog,mint,h.sp,vault,dest,token,owner,auth⟩
  have agree := h.inputs
  have posRegion := (hm.laid.2 1 (Nat.le_of_lt (full 1 (by decide)).1)).1
  have farmRegion := (hm.laid.2 0 (Nat.zero_le _)).1
  let stake := s.readU64 (stakeAddr s)
  let total := s.readU64 (totalAddr s)
  have hs : e.readU64 (stakeAddr s) = stake := record_word agree posRegion 160 (by decide)
  have ht : e.readU64 (totalAddr s) = total := record_word agree farmRegion 224 (by decide)
  have le := stake_checked r f e h.ret ok
  rw [pos,farm] at le
  change e.readU64 (stakeAddr s) ≤ e.readU64 (totalAddr s) at le
  rw [hs,ht] at le
  let p2 := Run.zero (Mach.mk r 541 [f] e)
  let b := set r 3 stake
  have p3 : Run _ _ ⟨b,542,[f],e⟩ := p2.snoc (loadWord _ _ _ _ _ _ r [f] e lean_farms_541 (congrArg (· + 160) loc.posPtr) hs)
  let c := set b 1 (e.readU8 (b 6 + 96)).toUInt64
  have p4 : Run _ _ ⟨c,543,[f],e⟩ := p3.snoc (by simp only [step,lean_farms_542]; rfl)
  let d := set c 2 total
  have p5 : Run _ _ ⟨d,544,[f],e⟩ := p4.snoc (loadWord _ _ _ _ _ _ c [f] e lean_farms_543 (congrArg (· + 224) loc.farmPtr) ht)
  let v := set d 4 (e.readU8 (d 9 + 132)).toUInt64
  have p6 : Run _ _ ⟨v,545,[f],e⟩ := p5.snoc (by simp only [step,lean_farms_544]; rfl)
  have yes : jumpTaken 176 (v 3) (v 2) = true := decide_eq_true le
  have p7 : Run _ _ ⟨v,549,[f],e⟩ := p6.snoc (by simp only [step,lean_farms_545,Src.get,ite_true,yes])
  let w := set v 2 (total - stake)
  have p8 : Run _ _ ⟨w,550,[f],e⟩ := p7.snoc (by simp only [step,lean_farms_549]; rfl)
  let pre := e.writeU64 (totalAddr s) (total - stake)
  have p9 : Run _ _ ⟨w,551,[f],pre⟩ := p8.snoc (storeWord _ _ _ _ _ _ w _ _ lean_farms_550 (congrArg (· + 224) loc.farmPtr) rfl)
  let post := pre.writeU64 (stakeAddr s) 0
  have p10 : Run _ _ ⟨w,552,[f],post⟩ := p9.snoc (by
    simp only [step,lean_farms_551]
    change Out.running ⟨w,552,[f],pre.writeU64 (w 7+160) 0⟩ = _
    rw [show w 7 = entry s 1 from loc.posPtr])
  have apart : Far (totalAddr s) 8 (stakeAddr s) 8 :=
    small_fields_far hm (full 0 (by decide)) (full 1 (by decide)) 224 160 (by decide) (by decide) (Or.inl (by decide))
  have totalPost : post.readU64 (totalAddr s) = total - stake :=
    (r64_w64_far apart).trans (Kit.readU64_writeU64_same _ _ _)
  refine ⟨le,w,post,p10,⟨by simp [h.ret,FarmOp.returnPC],Kit.readU64_writeU64_same _ _ _,totalPost,rfl,
    e,agree,loc,?_,?_,rfl⟩,h.handler,finish_tail p10 ok⟩
  · change (e.readU8 (r 6 + 96)).toUInt64 = _
    rw [farm]
  · change (e.readU8 (r 9 + 132)).toUInt64 = _
    rw [mint]

end FarmAudit.Guard.Exit
