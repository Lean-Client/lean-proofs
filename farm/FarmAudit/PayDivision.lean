import FarmAudit.PaySettlement
import Spec.MulDiv
namespace FarmAudit.Guard.Pay
open LeanSVM Spec Spec.Built FarmSafety Parser

def PaidPart (base : SvmState) (a b : UInt64) (f : Frame) (fs : List Frame) (o : Out) :=
  ∃ (z : UInt64) (e : SvmState), z.toNat = ratio a b ∧ e.readU64 0x200002ff8 = z ∧ (e = base.writeU64 0x200002ff8 z ∨ e = (base.writeU64 0x200003ff8 z).writeU64 0x200002ff8 z) ∧ Returns lean_farms.insns f fs 0 e o

private theorem slow_src (a b out : UInt64) (e : SvmState) :
    ∃ z : UInt64, z.toNat = ratio a b ∧ Kit.MD.mulDiv128Slow a b scaleW out e = .ok () (e.writeU64 out z) := by
  cases eq : Kit.MD.mulDiv128Slow a b scaleW out e with
  | ok u t =>
    obtain ⟨z,rfl,quot⟩ := Kit.MD.mulDiv128Slow_ok _ _ _ _ _ _ _ (by decide) eq
    exact ⟨z,quot,rfl⟩
  | err code t =>
    have bound := (Kit.MD.mulDiv128Slow_err _ _ _ _ _ _ _ (by decide) eq).1
    have le : b.toNat ≤ scaleW.toNat := by have := b.toNat_lt; change _ ≤ 18446744073709551615; omega
    have lim := Nat.mul_le_mul_left a.toNat le
    have lt := Nat.mul_lt_mul_of_pos_right a.toNat_lt (by decide : 0 < scaleW.toNat)
    exact False.elim ((Nat.not_le_of_lt ((Nat.div_lt_iff_lt_mul (by decide : 0 < scaleW.toNat)).mpr (Nat.lt_of_le_of_lt lim lt))) bound)

private theorem slow614 (r : Nat → UInt64) (hd : fs.length + 2 < 64) (den : r 3 = scaleW)
    (h : Halts lean_farms.insns ⟨r,614,f::fs,e⟩ o) :
    ∃ z : UInt64, z.toNat = ratio (r 1) (r 2) ∧ Returns lean_farms.insns f fs 0 (e.writeU64 (r 4) z) o := by
  obtain ⟨z,quot,eq⟩ := slow_src (r 1) (r 2) (r 4) e
  have eq' : Kit.MD.mulDiv128Slow (r 1) (r 2) (r 3) (r 4) e = .ok () (e.writeU64 (r 4) z) := by rw [den]; exact eq
  have res := slow_call (q := 614) (p := 591) (by simp [SlowAt]) (by simp [DivLoopAt]) hd h
  rw [eq'] at res
  exact ⟨z,quot,res⟩

private theorem finish684 (r : Nat → UInt64) (zero : r 0 = 0) (sp : r 10 = 0x200004000) (out : r 9 = 0x200002ff8)
    (read : e.readU64 0x200003ff8 = z) (h : Halts lean_farms.insns ⟨r,684,f::fs,e⟩ o) :
    Returns lean_farms.insns f fs 0 (e.writeU64 0x200002ff8 z) o := by
  iterate 5 (rw [halts_iff] at h; simp [step,Src.get,alu64,load,store,jumpTaken,Spec.set,zero,sp,out,read] at h)
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,h⟩

private theorem scale678 (r : Nat → UInt64) (depth : fs.length = 2) (den : r 8 = scaleW)
    (out : r 9 = 0x200002ff8) (sp : r 10 = 0x200004000)
    (h : Halts lean_farms.insns ⟨r,678,f::fs,e⟩ o) : PaidPart e (r 6) (r 7) f fs o := by
  iterate 6 (rw [halts_iff] at h; simp [step,Src.get,alu64,Spec.set,sp,depth,den,out] at h)
  obtain ⟨z,quot,u,u0,_,_,_,u9,u10,tail⟩ := slow614 _ (by simp [depth]) rfl h
  have result := finish684 u u0 u10 u9 (Kit.readU64_writeU64_same ..) tail
  exact ⟨z,_,quot,Kit.readU64_writeU64_same ..,Or.inr rfl,result⟩

private theorem scale690 (r : Nat → UInt64) (den : r 8 = scaleW) (out : r 9 = 0x200002ff8)
    (small : r 6 ||| r 7 ≤ 0xffffffff) (h : Halts lean_farms.insns ⟨r,690,f::fs,e⟩ o) : PaidPart e (r 6) (r 7) f fs o := by
  have fits (a b : UInt64) (small : a ||| b ≤ 0xffffffff) : a ≤ 0xffffffff ∧ b ≤ 0xffffffff := ⟨UInt64.le_trans UInt64.left_le_or small,UInt64.le_trans UInt64.right_le_or small⟩
  obtain ⟨sa,sb⟩ := fits _ _ small
  have lim := Nat.mul_le_mul (UInt64.le_iff_toNat_le.mp sa) (UInt64.le_iff_toNat_le.mp sb)
  have lt : (r 6).toNat * (r 7).toNat < 2^64 := Nat.lt_of_le_of_lt lim (by decide)
  iterate 7 (rw [halts_iff] at h; simp [step,Src.get,alu64,store,jumpTaken,Spec.set,den,out,scaleW] at h)
  refine ⟨r 6 * r 7 / scaleW,_,?_,Kit.readU64_writeU64_same ..,Or.inl rfl,_,rfl,rfl,rfl,rfl,rfl,rfl,h⟩
  rw [UInt64.toNat_div,UInt64.toNat_mul,Nat.mod_eq_of_lt lt]

private theorem scale677 (r : Nat → UInt64) (key : r 1 = r 6 ||| r 7) (max32 : r 5 = 0xffffffff)
    (depth : fs.length = 2) (den : r 8 = scaleW) (out : r 9 = 0x200002ff8) (sp : r 10 = 0x200004000)
    (h : Halts lean_farms.insns ⟨r,677,f::fs,e⟩ o) : PaidPart e (r 6) (r 7) f fs o := by
  rw [halts_iff] at h
  by_cases sm : r 6 ||| r 7 ≤ 0xffffffff
  · simp [step,Src.get,jumpTaken,key,max32,sm] at h; exact scale690 _ den out sm h
  · simp [step,Src.get,jumpTaken,key,max32,sm] at h; exact scale678 _ depth den out sp h

private theorem scale672 (r : Nat → UInt64) (depth : fs.length = 2) (den : r 8 = scaleW) (out : r 9 = 0x200002ff8)
    (sp : r 10 = 0x200004000) (h : Halts lean_farms.insns ⟨r,672,f::fs,e⟩ o) : PaidPart e (r 6) (r 7) f fs o := by
  by_cases az : r 6 = 0
  · iterate 4 (rw [halts_iff] at h; simp [step,Src.get,alu64,jumpTaken,store,az,out] at h)
    exact ⟨0,_,by simp [ratio,az],Kit.readU64_writeU64_same ..,Or.inl rfl,_,rfl,rfl,rfl,rfl,rfl,rfl,h⟩
  · rw [halts_iff] at h; simp [step,Src.get,jumpTaken,az] at h
    by_cases bz : r 7 = 0
    · iterate 4 (rw [halts_iff] at h; simp [step,Src.get,alu64,jumpTaken,store,bz,out] at h)
      exact ⟨0,_,by simp [ratio,bz],Kit.readU64_writeU64_same ..,Or.inl rfl,_,rfl,rfl,rfl,rfl,rfl,rfl,h⟩
    · iterate 3 (rw [halts_iff] at h; simp [step,Src.get,alu64,jumpTaken,Spec.set,bz] at h)
      rw [halts_iff] at h
      simp only [step,lean_farms_676,Src.get] at h
      let u := Spec.set (Spec.set (Spec.set r 1 (r 6)) 1 (r 6 ||| r 7)) 5 4294967295
      exact scale677 u rfl rfl depth den out sp h

theorem division667 (r : Nat → UInt64) (depth : fs.length = 2) (den : r 3 = scaleW) (out : r 4 = 0x200002ff8)
    (sp : r 10 = 0x200004000) (h : Halts lean_farms.insns ⟨r,667,f::fs,e⟩ o) : PaidPart e (r 1) (r 2) f fs o := by
  iterate 5 (rw [halts_iff] at h; simp [step,Src.get,alu64,jumpTaken,Spec.set,den,scaleW,out] at h)
  let u := Spec.set (Spec.set (Spec.set (Spec.set r 6 (r 1)) 7 (r 2)) 8 scaleW) 9 0x200002ff8
  exact scale672 u depth rfl rfl sp h
end FarmAudit.Guard.Pay
