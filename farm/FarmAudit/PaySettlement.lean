import FarmAudit.PayBranches
namespace FarmAudit.Guard.Pay
open LeanSVM Spec Spec.Built FarmSafety Parser

def ClaimSettlement (s after : SvmState) : Prop :=
  ∃ ret lo hi, ret ∈ [903,976,1039,1100] ∧ limbValue lo hi = sourceAccumulator s ∧ SettleVisit s after lo hi ret

private theorem active_settlement (active : ¬ effectiveSlot s ≤ farmLast s) (ready : Pay.Ready871 s after) (nz : farmTotal s ≠ 0)
    (val : sourceAccumulator s = limbValue (oldLo s) (oldHi s) + (whole s).toNat * LeanFarms.accS + fractionNat s) :
    ClaimSettlement s after := by
  obtain ⟨r,fs,e,z,ctx,wire,pd,zero,fz,hz,em,_,done_⟩ := ready
  obtain ⟨u,q,keep,next⟩ := quotient_882 r ctx zero fz em nz (runI_halts done_)
  obtain ⟨v,vr,vz,regs,hs,h⟩ := combine_892 u (keep.ten.trans ctx.sp) (keep.nine.trans ctx.accLow) ctx.accHigh q ctx.returns next
  have stack := regs.ten.trans (keep.ten.trans ctx.sp)
  have pos := regs.seven.trans (keep.seven.trans ctx.pos)
  have farm := regs.six.trans (keep.six.trans ctx.farm)
  have prior := regs.eight.trans (keep.eight.trans pd)
  have time : (e.readU64 0x200001ea0).toNat = bookedSlot s := by
    rw [ctx.effective,bookedSlot,Nat.max_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge (fun h => active (UInt64.le_iff_toNat_le.mpr h))))]
  rw [halts_iff] at h
  by_cases take : room s ≤ z
  · simp [step,jumpTaken,Src.get,vr,vz,take] at h
    obtain ⟨inc,visit⟩ := Pay.with_carry v farm prior wire time stack pos ctx.returns ctx.input ctx.handler h
    exact ⟨976,_,_,by decide,(carry_value hz hs inc take).trans val.symm,visit⟩
  · simp [step,jumpTaken,Src.get,vr,vz,take] at h
    have visit := Pay.without_carry v farm prior wire time stack pos (regs.nine.trans (keep.nine.trans ctx.accLow))
      ctx.returns ctx.input ctx.handler vz h
    exact ⟨903,_,_,by decide,(simple_value hz hs take).trans val.symm,visit⟩

private theorem skip_settle (r : Nat → UInt64) (pc : Nat) (sel : pc = 1032 ∨ pc = 1093)
    (ctx : BeforeAccrue s r fs e) (pd : r 8 = paid s) (wire : Wire s e)
    (time : (lastAt (pc+7) e).toNat = bookedSlot s)
    (h : Halts lean_farms.insns ⟨r,pc,fs,e⟩ (.exit 0 after)) :
    SettleVisit s after (oldLo s) (oldHi s) (pc+7) := by
  have depth := congrArg List.length ctx.returns
  simp at depth
  rcases sel with rfl|rfl
  all_goals
    iterate 7 (rw [halts_iff] at h; simp [step,Src.get,alu64,load,Spec.set,ctx.sp,ctx.pos,ctx.accHigh,ctx.accLow,depth] at h)
    refine ⟨_,_,_,_,rfl,ctx.returns,rfl,rfl,rfl,rfl,rfl,ctx.input,ctx.handler,?_,h⟩
    exact ⟨rfl,ctx.farm,rfl,pd,wire,rfl,ctx.accHigh,time⟩

theorem settlement_context (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 2)
    (ok : (ofBuild lean_farms).run s after) : ClaimSettlement s after := by
  obtain ⟨m,state,wire,pd,finish⟩ := window_from_entry hm ld tag ok
  have original := state
  obtain ⟨r,pc,fs,e⟩ := m
  obtain ⟨⟨pcEq,eff,last,rate,farm,pos,sp,ag,handler⟩,effStack,lastStack,total,high,low,ret⟩ := state
  change pc = 841 at pcEq
  subst pc
  have ctx : BeforeAccrue s r fs e := ⟨sp,pos,farm,low,high,total,effStack,lastStack,ret,ag,handler⟩
  have re : r 0 = effectiveSlot s := eff
  have rl : r 5 = farmLast s := last
  obtain ⟨fuel,hh⟩ := finish
  have h := runI_halts hh
  by_cases stale : effectiveSlot s ≤ farmLast s
  · rw [halts_iff] at h; simp [step,Src.get,jumpTaken,re,rl,stale] at h
    have time : (lastAt 1100 e).toNat = bookedSlot s := by
      change (e.readU64 0x200001ec0).toNat = _
      rw [ctx.last,bookedSlot,Nat.max_eq_left (UInt64.le_iff_toNat_le.mp stale)]
    exact ⟨1100,_,_,by decide,(inactive_value (Or.inl stale)).symm,skip_settle r 1093 (Or.inr rfl) ctx pd wire time h⟩
  · by_cases empty : farmTotal s = 0
    · iterate 3 (rw [halts_iff] at h; simp [step,Src.get,jumpTaken,load,Spec.set,re,rl,ctx.sp,ctx.total,stale,empty] at h)
      let a := Spec.set r 0 0
      have keep : BeforeAccrue s a fs e := ctx.regs (by intro i hi; simp [a,Spec.set,show i ≠ 0 by omega])
      have time : (lastAt 1039 e).toNat = bookedSlot s := by
        change (e.readU64 0x200001ea0).toNat = _
        rw [ctx.effective,bookedSlot,Nat.max_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge (fun h => stale (UInt64.le_iff_toNat_le.mpr h))))]
      exact ⟨1039,_,_,by decide,(inactive_value (Or.inr empty)).symm,skip_settle a 1032 (Or.inl rfl) keep pd wire time h⟩
    · obtain ⟨ready,exactE⟩ := active_resume original wire pd stale empty ⟨fuel,hh⟩
      exact active_settlement stale ready empty (active_value stale empty exactE)
end FarmAudit.Guard.Pay
