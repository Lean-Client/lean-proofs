import FarmAudit.TokenKind
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

private theorem scan_done (r : Nat → UInt64) (e : SvmState) (f : Frame) (fs : List Frame) :
    ∃ v, Run 2 ⟨r,324,f::fs,e⟩ ⟨v,f.ret,fs,e⟩ ∧ v 0 = 0 ∧ Restored f v := by
  let z := set r 0 0
  have begin : Run 1 ⟨r,324,f::fs,e⟩ ⟨z,325,f::fs,e⟩ :=
    (Run.zero _).snoc (by simp only [step,lean_farms_324]; rfl)
  obtain ⟨v,ret,out,keep⟩ := pop_result 325 lean_farms_325 z f fs e
  exact ⟨v,begin.snoc ret,out,keep⟩

/-- Induction follows the executable counter. The standard and executable use
    the same little-endian halfword reads and modular offset arithmetic. -/
theorem scan_allowed (fuel : Nat) (r : Nat → UInt64) (e : SvmState) (f : Frame) (fs : List Frame)
    (count : (r 4).toNat = fuel)
    (allowed : extsAllowed (fun j => e.mem (r 1+j)) (r 2) fuel (r 3) = true) :
    ∃ n v, Run n ⟨r,307,f::fs,e⟩ ⟨v,f.ret,fs,e⟩ ∧ v 0 = 0 ∧ Restored f v := by
  induction fuel generalizing r with
  | zero => contradiction
  | succ fuel ih =>
    let stop := r 3 + 4
    let typ := e.readU16 (r 1 + r 3)
    have nz : r 4 ≠ 0 := by intro h; rw [h] at count; exact Nat.noConfusion count
    have gate : jumpTaken 16 (r 4) 0 = false := beq_eq_false_iff_ne.mpr nz
    have p1 : Run 1 ⟨r,307,f::fs,e⟩ ⟨r,308,f::fs,e⟩ :=
      (Run.zero _).snoc (by simp only [step,lean_farms_307,Src.get,ite_true,gate,Bool.false_eq_true,ite_false])
    let a := set r 5 (r 3)
    have p2 : Run 2 _ ⟨a,309,f::fs,e⟩ := p1.snoc (movReg 308 5 3 r _ _ lean_farms_308)
    let b := set a 5 stop
    have p3 : Run 3 _ ⟨b,310,f::fs,e⟩ := p2.snoc (addImm 309 5 4 stop a _ _ lean_farms_309 rfl)
    by_cases short : r 2 < stop
    · have takeIt : jumpTaken 160 (b 2) (b 5) = true := decide_eq_true short
      have toDone : Run 4 _ ⟨b,324,f::fs,e⟩ := p3.snoc (by simp only [step,lean_farms_310,Src.get,ite_true,takeIt])
      obtain ⟨v,tail,endVal,pres⟩ := scan_done b e f fs
      exact ⟨_,v,run_append toDone tail,endVal,pres⟩
    · have skip : jumpTaken 160 (b 2) (b 5) = false := decide_eq_false short
      have p4 : Run 4 _ ⟨b,311,f::fs,e⟩ := p3.snoc (by simp only [step,lean_farms_310,Src.get,ite_true,skip,Bool.false_eq_true,ite_false])
      let c := set b 6 (r 1)
      have p5 : Run 5 _ ⟨c,312,f::fs,e⟩ := p4.snoc (movReg 311 6 1 b _ _ lean_farms_311)
      let d := set c 6 (r 1 + r 3)
      have p6 : Run 6 _ ⟨d,313,f::fs,e⟩ := p5.snoc (by simp only [step,lean_farms_312]; rfl)
      let u := set d 6 typ.toUInt64
      have p7 : Run 7 _ ⟨u,314,f::fs,e⟩ := p6.snoc (by simp only [step,lean_farms_313]; change Out.running ⟨set d 6 (e.readU16 (_ + 0)).toUInt64,_,_,_⟩ = _; rw [UInt64.add_zero]; rfl)
      by_cases empty : typ = 0
      · have z : u 6 = 0 := congrArg UInt16.toUInt64 empty
        have toDone : Run 8 _ ⟨u,324,f::fs,e⟩ := p7.snoc (by simp only [step,lean_farms_314,Src.get,z]; rfl)
        obtain ⟨v,tail,endVal,pres⟩ := scan_done u e f fs
        exact ⟨_,v,run_append toDone tail,endVal,pres⟩
      · have notZero : u 6 ≠ 0 := by
          intro z; apply empty; apply UInt16.toNat_inj.mp
          have hz := congrArg UInt64.toNat z
          change typ.toUInt64.toNat = 0 at hz
          exact hz
        have skipZero : jumpTaken 16 (u 6) 0 = false := beq_eq_false_iff_ne.mpr notZero
        have p8 : Run 8 _ ⟨u,315,f::fs,e⟩ := p7.snoc (by simp only [step,lean_farms_314,Src.get,ite_true,skipZero,Bool.false_eq_true,ite_false])
        change ¬r 2 < r 3 + 4 at short
        change e.readU16 (r 1 + r 3) ≠ 0 at empty
        simp only [extsAllowed,ite_eq_right short,LeanFarms.u16At_view,ite_eq_right empty,
          Bool.and_eq_true,extAllowed,decide_eq_true_eq] at allowed
        obtain ⟨⟨lo,hi⟩,rest⟩ := allowed
        have low : ¬ u 6 < 18 := by
          apply UInt64.not_lt.mpr; apply UInt64.le_iff_toNat_le.mpr
          exact UInt16.le_iff_toNat_le.mp lo
        have high : ¬ 23 < u 6 := by
          apply UInt64.not_lt.mpr; apply UInt64.le_iff_toNat_le.mpr
          exact UInt16.le_iff_toNat_le.mp hi
        have below : jumpTaken 160 (u 6) 18 = false := decide_eq_false low
        have above : jumpTaken 32 (u 6) 23 = false := decide_eq_false high
        have p9 : Run 9 _ ⟨u,316,f::fs,e⟩ := p8.snoc (by simp only [step,lean_farms_315,Src.get,ite_true,below,Bool.false_eq_true,ite_false])
        have p10 : Run 10 _ ⟨u,317,f::fs,e⟩ := p9.snoc (by simp only [step,lean_farms_316,Src.get,ite_true,above,Bool.false_eq_true,ite_false])
        let v := set u 3 (r 3 + 2)
        let w := set v 3 (r 3 + 2 + r 1)
        let size := (e.readU16 (r 1 + (r 3 + 2))).toUInt64
        let x := set w 3 size
        let y := set x 5 (stop + size)
        let z := set y 4 (r 4 + 0xffffffffffffffff)
        let q := set z 3 (stop + size)
        have p11 : Run 11 _ ⟨v,318,f::fs,e⟩ := p10.snoc (addImm _ _ _ _ u _ _ lean_farms_317 rfl)
        have p12 : Run 12 _ ⟨w,319,f::fs,e⟩ := p11.snoc (by simp only [step,lean_farms_318]; rfl)
        have p13 : Run 13 _ ⟨x,320,f::fs,e⟩ := p12.snoc (by
          simp only [step,lean_farms_319]
          change Out.running ⟨set w 3 (e.readU16 ((r 3 + 2 + r 1) + 0)).toUInt64,_,_,_⟩ = _
          rw [UInt64.add_zero,UInt64.add_comm (r 3 + 2)])
        have p14 : Run 14 _ ⟨y,321,f::fs,e⟩ := p13.snoc (by simp only [step,lean_farms_320]; rfl)
        have p15 : Run 15 _ ⟨z,322,f::fs,e⟩ := p14.snoc (addImm _ _ _ _ y _ _ lean_farms_321 rfl)
        have p16 : Run 16 _ ⟨q,323,f::fs,e⟩ := p15.snoc (movReg _ _ _ z _ _ lean_farms_322)
        have p17 : Run 17 _ ⟨q,307,f::fs,e⟩ := p16.snoc (by simp only [step,lean_farms_323])
        have dec : (q 4).toNat = fuel := by
          change (r 4 + 0xffffffffffffffff).toNat = _
          rw [UInt64.toNat_add,count]
          have bd := (r 4).toNat_lt
          change (fuel+1+18446744073709551615) % (2^64) = _
          omega
        obtain ⟨_,out,tail,last,pres⟩ := ih q dec rest
        exact ⟨_,out,run_append p17 tail,last,pres⟩

end FarmAudit
