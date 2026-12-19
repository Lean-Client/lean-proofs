import FarmAudit.LimbAccounting
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser

def ClaimSettlement (s after : SvmState) : Prop :=
  ∃ ret lo hi, ret ∈ [903,976,1039,1100] ∧ limbValue lo hi = sourceAccumulator s ∧ SettleVisit s after lo hi ret

private theorem active_settlement (ready : Ready871 s after) (nz : farmTotal s ≠ 0)
    (val : sourceAccumulator s = limbValue (oldLo s) (oldHi s) + (whole s).toNat * LeanFarms.accS + fractionNat s) :
    ClaimSettlement s after := by
  obtain ⟨r,fs,e,z,ctx,zero,fz,hz,em,_,done_⟩ := ready
  obtain ⟨u,q,keep,next⟩ := quotient_882 r ctx zero fz em nz (runI_halts done_)
  obtain ⟨v,vr,vz,regs,hs,h⟩ := combine_892 u (keep.ten.trans ctx.sp) (keep.nine.trans ctx.accLow) ctx.accHigh q ctx.returns next
  have stack := regs.ten.trans (keep.ten.trans ctx.sp)
  have pos := regs.seven.trans (keep.seven.trans ctx.pos)
  rw [halts_iff] at h
  by_cases take : room s ≤ z
  · simp [step,jumpTaken,Src.get,vr,vz,take] at h
    obtain ⟨inc,visit⟩ := with_carry v stack pos ctx.returns ctx.input ctx.handler h
    exact ⟨976,_,_,by decide,(carry_value hz hs inc take).trans val.symm,visit⟩
  · simp [step,jumpTaken,Src.get,vr,vz,take] at h
    have visit := without_carry v stack pos (regs.nine.trans (keep.nine.trans ctx.accLow))
      ctx.returns ctx.input ctx.handler vz h
    exact ⟨903,_,_,by decide,(simple_value hz hs take).trans val.symm,visit⟩

private theorem legacy_visit (arg : SettleArgs s v ret) (out : settleOutput ret = 0x200001fd0)
    (finish : Finishes v after) : SettleVisit s after (oldLo s) (oldHi s) ret := by
  obtain ⟨pc,returns,ptr,lo,hi,dst,ctx⟩ := arg
  obtain ⟨r,pc',fs,e⟩ := v
  change pc' = 707 at pc
  subst pc'
  change fs.map Frame.ret = [ret,147] at returns
  cases fs with
  | nil => cases returns
  | cons f fs =>
    obtain ⟨rt,rest⟩ := List.cons.inj returns
    obtain ⟨_,hh⟩ := finish
    exact ⟨r,f,fs,e,rt,rest,ptr,lo,hi,dst.trans out.symm,ctx.sp,ctx.input,ctx.handler,runI_halts hh⟩

theorem settlement_from_entry (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 2)
    (ok : (ofBuild lean_farms).run s after) : ClaimSettlement s after := by
  obtain ⟨_,_,_,_,_,v,_,_,call,finish⟩ := claim_call_from_entry hm ld tag ok
  by_cases stale : effectiveSlot s ≤ farmLast s
  · simp only [ClaimCall,stale,ite_true] at call
    exact ⟨1100,_,_,by decide,(inactive_value (Or.inl stale)).symm,legacy_visit call rfl finish⟩
  · by_cases empty : farmTotal s = 0
    · simp only [ClaimCall,stale,empty,ite_false,ite_true] at call
      exact ⟨1039,_,_,by decide,(inactive_value (Or.inr empty)).symm,legacy_visit call rfl finish⟩
    · obtain ⟨ready,ex⟩ := active_from_entry hm ld tag ok stale empty
      exact active_settlement ready empty (active_value stale empty ex)
end FarmAudit.Guard
