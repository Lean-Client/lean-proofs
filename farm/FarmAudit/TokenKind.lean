import FarmAudit.TokenState
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

theorem kind_spl (r : Nat → UInt64) (f : Frame) (fs : List Frame) (e : SvmState)
    (hk : Kit.key e (r 1) = Kit.tokenProgramKey) :
    ∃ n v, Run n ⟨r,265,f::fs,e⟩ ⟨v,f.ret,fs,e⟩ ∧ v 0 = 1 ∧ Restored f v := by
  change (e.readU64 (r 1),e.readU64 (r 1+8),e.readU64 (r 1+16),e.readU64 (r 1+24)) =
    ((0x93a165d7e1f6dd06 : UInt64),0xac79ebce46e1cbd9,0x91375b5fed85b41c,0xa900ff7e85f58c3a) at hk
  simp only [Prod.mk.injEq] at hk
  obtain ⟨w0,w1,w2,w3⟩ := hk
  have begin := Run.zero (Mach.mk r 265 (f::fs) e)
  let r265 := set r 2 0x93a165d7e1f6dd06
  have p265 : Run _ _ ⟨r265,266,f::fs,e⟩ := begin.snoc (loadWord 265 2 1 0 _ _ r _ e lean_farms_265 (UInt64.add_zero _) w0)
  let r266 := set r265 3 0xac79ebce46e1cbd9
  have p266 : Run _ _ ⟨r266,267,f::fs,e⟩ := p265.snoc (loadWord 266 3 1 8 _ _ r265 _ e lean_farms_266 rfl w1)
  let r267 := set r266 4 0x91375b5fed85b41c
  have p267 : Run _ _ ⟨r267,268,f::fs,e⟩ := p266.snoc (loadWord 267 4 1 16 _ _ r266 _ e lean_farms_267 rfl w2)
  let r268 := set r267 1 0xa900ff7e85f58c3a
  have p268 : Run _ _ ⟨r268,269,f::fs,e⟩ := p267.snoc (loadWord 268 1 1 24 _ _ r267 _ e lean_farms_268 rfl w3)
  let r269 := set r268 5 0x93a165d7e1f6dd06
  have p269 : Run _ _ ⟨r269,271,f::fs,e⟩ := p268.snoc (lddw_reg 269 5 _ _ _ _ lean_farms_269)
  have gate271 : jumpTaken 80 (r269 2) (r269 5) = false := by
    change jumpTaken 80 0x93a165d7e1f6dd06 0x93a165d7e1f6dd06 = _; decide
  have p271 : Run _ _ ⟨r269,272,f::fs,e⟩ := p269.snoc (by simp only [step,lean_farms_271,Src.get,ite_true,gate271,Bool.false_eq_true,ite_false])
  let r272 := set r269 5 0xac79ebce46e1cbd9
  have p272 : Run _ _ ⟨r272,274,f::fs,e⟩ := p271.snoc (lddw_reg 272 5 _ _ _ _ lean_farms_272)
  have gate274 : jumpTaken 80 (r272 3) (r272 5) = false := by
    change jumpTaken 80 0xac79ebce46e1cbd9 0xac79ebce46e1cbd9 = _; decide
  have p274 : Run _ _ ⟨r272,275,f::fs,e⟩ := p272.snoc (by simp only [step,lean_farms_274,Src.get,ite_true,gate274,Bool.false_eq_true,ite_false])
  let r275 := set r272 5 0x91375b5fed85b41c
  have p275 : Run _ _ ⟨r275,277,f::fs,e⟩ := p274.snoc (lddw_reg 275 5 _ _ _ _ lean_farms_275)
  have gate277 : jumpTaken 80 (r275 4) (r275 5) = false := by
    change jumpTaken 80 0x91375b5fed85b41c 0x91375b5fed85b41c = _; decide
  have p277 : Run _ _ ⟨r275,278,f::fs,e⟩ := p275.snoc (by simp only [step,lean_farms_277,Src.get,ite_true,gate277,Bool.false_eq_true,ite_false])
  let r278 := set r275 5 0xa900ff7e85f58c3a
  have p278 : Run _ _ ⟨r278,280,f::fs,e⟩ := p277.snoc (lddw_reg 278 5 _ _ _ _ lean_farms_278)
  have gate280 : jumpTaken 16 (r278 1) (r278 5) = true := by
    change jumpTaken 16 0xa900ff7e85f58c3a 0xa900ff7e85f58c3a = _; decide
  have p280 : Run _ _ ⟨r278,305,f::fs,e⟩ := p278.snoc (by simp only [step,lean_farms_280,Src.get,ite_true,gate280])
  let z := set r278 0 1
  have p305 : Run _ _ ⟨z,306,f::fs,e⟩ := p280.snoc (by simp only [step,lean_farms_305]; rfl)
  obtain ⟨v,endStep,out,keep⟩ := pop_result 306 lean_farms_306 z f fs e
  exact ⟨_,v,p305.snoc endStep,out,keep⟩

theorem kind_extended (r : Nat → UInt64) (f : Frame) (fs : List Frame) (e : SvmState)
    (hk : Kit.key e (r 1) = FarmSafety.token2022Key) :
    ∃ n v, Run n ⟨r,265,f::fs,e⟩ ⟨v,f.ret,fs,e⟩ ∧ v 0 = 2 ∧ Restored f v := by
  change (e.readU64 (r 1),e.readU64 (r 1+8),e.readU64 (r 1+16),e.readU64 (r 1+24)) =
    ((0xde8f75eee1f6dd06 : UInt64),0xdacd6ce4bc5d4218,0x270db9834dfc1ab6,0xfc8ba1d828f9bdfe) at hk
  simp only [Prod.mk.injEq] at hk
  obtain ⟨w0,w1,w2,w3⟩ := hk
  have begin := Run.zero (Mach.mk r 265 (f::fs) e)
  let r265 := set r 2 0xde8f75eee1f6dd06
  have p265 : Run _ _ ⟨r265,266,f::fs,e⟩ := begin.snoc (loadWord 265 2 1 0 _ _ r _ e lean_farms_265 (UInt64.add_zero _) w0)
  let r266 := set r265 3 0xdacd6ce4bc5d4218
  have p266 : Run _ _ ⟨r266,267,f::fs,e⟩ := p265.snoc (loadWord 266 3 1 8 _ _ r265 _ e lean_farms_266 rfl w1)
  let r267 := set r266 4 0x270db9834dfc1ab6
  have p267 : Run _ _ ⟨r267,268,f::fs,e⟩ := p266.snoc (loadWord 267 4 1 16 _ _ r266 _ e lean_farms_267 rfl w2)
  let r268 := set r267 1 0xfc8ba1d828f9bdfe
  have p268 : Run _ _ ⟨r268,269,f::fs,e⟩ := p267.snoc (loadWord 268 1 1 24 _ _ r267 _ e lean_farms_268 rfl w3)
  let r269 := set r268 5 0x93a165d7e1f6dd06
  have p269 : Run _ _ ⟨r269,271,f::fs,e⟩ := p268.snoc (lddw_reg 269 5 _ _ _ _ lean_farms_269)
  have gate271 : jumpTaken 80 (r269 2) (r269 5) = true := by
    change jumpTaken 80 0xde8f75eee1f6dd06 0x93a165d7e1f6dd06 = _; decide
  have p271 : Run _ _ ⟨r269,281,f::fs,e⟩ := p269.snoc (by simp only [step,lean_farms_271,Src.get,ite_true,gate271])
  let r281 := set r269 5 0xde8f75eee1f6dd06
  have p281 : Run _ _ ⟨r281,283,f::fs,e⟩ := p271.snoc (lddw_reg 281 5 _ _ _ _ lean_farms_281)
  have gate283 : jumpTaken 16 (r281 2) (r281 5) = true := by
    change jumpTaken 16 0xde8f75eee1f6dd06 0xde8f75eee1f6dd06 = _; decide
  have p283 : Run _ _ ⟨r281,286,f::fs,e⟩ := p281.snoc (by simp only [step,lean_farms_283,Src.get,ite_true,gate283])
  let r286 := set r281 5 0xdacd6ce4bc5d4218
  have p286 : Run _ _ ⟨r286,288,f::fs,e⟩ := p283.snoc (lddw_reg 286 5 _ _ _ _ lean_farms_286)
  have gate288 : jumpTaken 16 (r286 3) (r286 5) = true := by
    change jumpTaken 16 0xdacd6ce4bc5d4218 0xdacd6ce4bc5d4218 = _; decide
  have p288 : Run _ _ ⟨r286,291,f::fs,e⟩ := p286.snoc (by simp only [step,lean_farms_288,Src.get,ite_true,gate288])
  let r291 := set r286 5 0x270db9834dfc1ab6
  have p291 : Run _ _ ⟨r291,293,f::fs,e⟩ := p288.snoc (lddw_reg 291 5 _ _ _ _ lean_farms_291)
  have gate293 : jumpTaken 16 (r291 4) (r291 5) = true := by
    change jumpTaken 16 0x270db9834dfc1ab6 0x270db9834dfc1ab6 = _; decide
  have p293 : Run _ _ ⟨r291,296,f::fs,e⟩ := p291.snoc (by simp only [step,lean_farms_293,Src.get,ite_true,gate293])
  let r296 := set r291 5 0xfc8ba1d828f9bdfe
  have p296 : Run _ _ ⟨r296,298,f::fs,e⟩ := p293.snoc (lddw_reg 296 5 _ _ _ _ lean_farms_296)
  have gate298 : jumpTaken 16 (r296 1) (r296 5) = true := by
    change jumpTaken 16 0xfc8ba1d828f9bdfe 0xfc8ba1d828f9bdfe = _; decide
  have p298 : Run _ _ ⟨r296,301,f::fs,e⟩ := p296.snoc (by simp only [step,lean_farms_298,Src.get,ite_true,gate298])
  let z := set r296 0 2
  have p301 : Run _ _ ⟨z,302,f::fs,e⟩ := p298.snoc (by simp only [step,lean_farms_301]; rfl)
  obtain ⟨v,endStep,out,keep⟩ := pop_result 302 lean_farms_302 z f fs e
  exact ⟨_,v,p301.snoc endStep,out,keep⟩
end FarmAudit
