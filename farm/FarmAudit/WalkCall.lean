import FarmAudit.NextCursor
import FarmAudit.ExtraCursor

namespace FarmAudit
open LeanSVM Spec Spec.Built

private theorem next_full_frame (r : Nat → UInt64) (f : Frame) (fs : List Frame) (e : SvmState)
    (full : e.readU8 (r 1) = 255) :
    ∃ m, Run 8 ⟨r,197,f :: fs,e⟩ m ∧ m.pc = f.ret ∧ m.frames = fs ∧
      m.reg 0 = nextAcc e (r 1) ∧ m.env = e ∧ m.reg 10 = f.r10 ∧ m.reg 6 = f.r6 ∧ m.reg 7 = f.r7 ∧ m.reg 8 = f.r8 ∧ m.reg 9 = f.r9 := by
  let a := set r 2 (e.readU8 (r 1 + 0)).toUInt64
  let b := set a 2 (e.readU64 (r 1 + 80))
  let c := set b 2 (b 2 + 10343)
  let d := set c 2 (c 2 &&& 0xfffffffffffffff8)
  let u := set d 1 (r 1 + d 2)
  let v := set u 0 (u 1)
  have a2 : a 2 = 255 := by
    change (e.readU8 (r 1 + 0)).toUInt64 = 255
    rw [UInt64.add_zero,full]; rfl
  have p1 : Run 1 ⟨r,197,f::fs,e⟩ ⟨a,198,f::fs,e⟩ :=
    (Run.zero _).snoc (by simp only [step,lean_farms_197]; rfl)
  have p2 : Run 2 _ ⟨a,203,f::fs,e⟩ := p1.snoc (by simp only [step,lean_farms_198,Src.get,a2]; rfl)
  have p3 : Run 3 _ ⟨b,204,f::fs,e⟩ := p2.snoc (by simp only [step,lean_farms_203]; rfl)
  have p4 : Run 4 _ ⟨c,205,f::fs,e⟩ := p3.snoc (by simp only [step,lean_farms_204]; rfl)
  have p5 : Run 5 _ ⟨d,206,f::fs,e⟩ := p4.snoc (by simp only [step,lean_farms_205]; rfl)
  have p6 : Run 6 _ ⟨u,207,f::fs,e⟩ := p5.snoc (by simp only [step,lean_farms_206]; rfl)
  have p7 : Run 7 _ ⟨v,208,f::fs,e⟩ := p6.snoc (by simp only [step,lean_farms_207]; rfl)
  let out := set (set (set (set (set v 6 f.r6) 7 f.r7) 8 f.r8) 9 f.r9) 10 f.r10
  refine ⟨⟨out,f.ret,fs,e⟩,p7.snoc (by simp only [step,lean_farms_208]; rfl),rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  change r 1 + ((e.readU64 (r 1 + 80) + 10343) &&& 0xfffffffffffffff8) = _
  rw [nextAcc,ite_eq_left full,UInt64.add_comm (r 1)]


private theorem next_duplicate_frame (r : Nat → UInt64) (f : Frame) (fs : List Frame) (e : SvmState)
    (dup : e.readU8 (r 1) ≠ 255) :
    ∃ m, Run 6 ⟨r,197,f :: fs,e⟩ m ∧ m.pc = f.ret ∧ m.frames = fs ∧
      m.reg 0 = nextAcc e (r 1) ∧ m.env = e ∧ m.reg 10 = f.r10 ∧ m.reg 6 = f.r6 ∧ m.reg 7 = f.r7 ∧ m.reg 8 = f.r8 ∧ m.reg 9 = f.r9 := by
  let a := set r 2 (e.readU8 (r 1 + 0)).toUInt64
  let b := set a 2 (r 1)
  let c := set b 2 (r 1 + 8)
  let v := set c 0 (c 2)
  have ne : a 2 ≠ 255 := by
    change (e.readU8 (r 1 + 0)).toUInt64 ≠ 255
    rw [UInt64.add_zero]
    exact fun h => dup ((u8_toUInt64_eq _ 255 (by decide)).mp h)
  have branch : jumpTaken 16 (a 2) 255 = false := by
    change (a 2 == 255) = false
    exact beq_eq_false_iff_ne.mpr ne
  have p1 : Run 1 ⟨r,197,f::fs,e⟩ ⟨a,198,f::fs,e⟩ :=
    (Run.zero _).snoc (by simp only [step,lean_farms_197]; rfl)
  have p2 : Run 2 _ ⟨a,199,f::fs,e⟩ := p1.snoc (by
    simp only [step,lean_farms_198,Src.get,ite_true,branch,Bool.false_eq_true,ite_false])
  have p3 : Run 3 _ ⟨b,200,f::fs,e⟩ := p2.snoc (by simp only [step,lean_farms_199]; rfl)
  have p4 : Run 4 _ ⟨c,201,f::fs,e⟩ := p3.snoc (by simp only [step,lean_farms_200]; rfl)
  have p5 : Run 5 _ ⟨v,202,f::fs,e⟩ := p4.snoc (by simp only [step,lean_farms_201]; rfl)
  let out := set (set (set (set (set v 6 f.r6) 7 f.r7) 8 f.r8) 9 f.r9) 10 f.r10
  refine ⟨⟨out,f.ret,fs,e⟩,p5.snoc (by simp only [step,lean_farms_202]; rfl),rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  change r 1 + 8 = _
  rw [nextAcc,ite_eq_right dup]


theorem invoke_cursor {pc : Nat} (site : lean_farms.insns.getD pc .bad = .call 197)
    (r : Nat → UInt64) (fs : List Frame) (e : SvmState) (room : fs.length + 1 < 64) :
    ∃ n r', Run n ⟨r,pc,fs,e⟩ ⟨r',pc+1,fs,e⟩ ∧ r' 0 = nextAcc e (r 1) ∧
      r' 6 = r 6 ∧ r' 7 = r 7 ∧ r' 8 = r 8 ∧ r' 9 = r 9 ∧ r' 10 = r 10 := by
  let f : Frame := ⟨r 6,r 7,r 8,r 9,r 10,pc+1⟩
  let u := set r 10 (r 10 + 4096)
  have one : Run 1 ⟨r,pc,fs,e⟩ ⟨u,197,f::fs,e⟩ := (Run.zero _).snoc (by
    simp only [step,site,show ¬ 64 ≤ fs.length + 1 by omega,ite_false]; rfl)
  by_cases ht : e.readU8 (r 1) = 255
  · obtain ⟨⟨v,k,gs,t⟩,hr,back,frames,val,env,sp,h6,h7,h8,h9⟩ := next_full_frame u f fs e ht
    change k = pc+1 at back
    change gs = fs at frames
    change t = e at env
    subst k gs t
    exact ⟨_,v,run_append one hr,val,h6,h7,h8,h9,sp⟩
  · obtain ⟨⟨v,k,gs,t⟩,hr,back,frames,val,env,sp,h6,h7,h8,h9⟩ := next_duplicate_frame u f fs e ht
    change k = pc+1 at back
    change gs = fs at frames
    change t = e at env
    subst k gs t
    exact ⟨_,v,run_append one hr,val,h6,h7,h8,h9,sp⟩

end FarmAudit
