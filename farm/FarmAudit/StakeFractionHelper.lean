import FarmAudit.StakeWindowContract
namespace FarmAudit.Guard.Staking.Fraction
open LeanSVM Spec Spec.Built FarmSafety Parser

/-- Caller-selected output address of the shared fraction helper. -/
def fractionEnv (dest : UInt64) (s e : SvmState) (z : UInt64) :=
  if remWord s = 0 then e.writeU64 dest z
  else (e.writeU64 0x200002ff8 z).writeU64 dest z

private theorem ret_zero (r : Nat → UInt64) (out : r 9 = dest)
    (h : Halts lean_farms.insns ⟨r,701,f::fs,e⟩ o) :
    Returns lean_farms.insns f fs 0 (e.writeU64 dest 0) o := by
  iterate 3 (rw [halts_iff] at h; simp [step,Src.get,store,alu64,out] at h)
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,h⟩

private theorem ret_slow (r : Nat → UInt64) (hz : r 0 = 0) (out : r 9 = dest)
    (sp : r 10 = 0x200003000) (t : SvmState) (z : UInt64)
    (read : t.readU64 0x200002ff8 = z)
    (h : Halts lean_farms.insns ⟨r,684,f::fs,t⟩ o) :
    Returns lean_farms.insns f fs 0 (t.writeU64 dest z) o := by
  iterate 5 (rw [halts_iff] at h; simp [step,Src.get,store,load,alu64,jumpTaken,Spec.set,hz,out,sp,read] at h)
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,h⟩

private theorem mask_or (x : UInt64) : x ||| 0xffffffffffffffff = 0xffffffffffffffff := by
  bv_decide

private theorem call_at_678 (r : Nat → UInt64) (hd : fs.length = 1)
    (a : r 6 = remWord s) (b : r 7 = 0xffffffffffffffff) (c : r 8 = farmTotal s)
    (out : r 9 = dest) (sp : r 10 = 0x200003000) (nz : farmTotal s ≠ 0)
    (h : Halts lean_farms.insns ⟨r,678,f::fs,e⟩ o) :
    ∃ z : UInt64, z.toNat = fractionNat s ∧ Returns lean_farms.insns f fs 0
      ((e.writeU64 0x200002ff8 z).writeU64 dest z) o := by
  iterate 6 (rw [halts_iff] at h; simp [step,alu64,Src.get,Spec.set,sp,hd,a,b,c,out] at h)
  obtain ⟨z,quo,u,uz,_,_,_,u9,usp,rest⟩ := slow_fraction _ (by simp [hd]) rfl rfl rfl rfl nz h
  exact ⟨z,quo,ret_slow u uz u9 usp _ z (Kit.readU64_writeU64_same ..) rest⟩

private theorem residual (trace : Run n m v) (h : Halts lean_farms.insns m o) : Halts lean_farms.insns v o := by
  induction trace with
  | zero => exact h
  | snoc _ edge ih => have prev := ih h; rw [halts_iff,edge] at prev; exact prev

set_option maxRecDepth 32000 in
private theorem positive672 (r : Nat → UInt64) (a : r 6 = remWord s)
    (b : r 7 = 0xffffffffffffffff) (zero : remWord s ≠ 0) :
    ∃ u, Run 6 ⟨r,672,fs,e⟩ ⟨u,678,fs,e⟩ ∧ ∀ i, 6 ≤ i → u i = r i := by
  have p := Run.zero (Mach.mk r 672 fs e)
  have p1 : Run 1 _ ⟨r,673,fs,e⟩ := p.snoc (by simp [step,jumpTaken,Src.get,a,zero])
  have p2 : Run 2 _ ⟨r,674,fs,e⟩ := p1.snoc (by simp [step,jumpTaken,Src.get,b])
  let v := Spec.set r 1 (remWord s)
  have p3 : Run 3 _ ⟨v,675,fs,e⟩ := p2.snoc (by simp [step,alu64,Src.get,a,v])
  let w := Spec.set v 1 0xffffffffffffffff
  have p4 : Run 4 _ ⟨w,676,fs,e⟩ := p3.snoc (by simp [step,alu64,Src.get,v,w,Spec.set,b,mask_or])
  let u := Spec.set w 5 4294967295
  have p5 : Run 5 _ ⟨u,677,fs,e⟩ := p4.snoc (by simp only [step,lean_farms_676,Src.get]; rfl)
  have tst : jumpTaken 176 (u 1) (u 5) = false := by change decide ((0xffffffffffffffff : UInt64) ≤ 4294967295) = false; decide
  have p6 : Run 6 _ ⟨u,678,fs,e⟩ := p5.snoc (by simp only [step,lean_farms_677,Src.get,ite_true,tst]; rfl)
  exact ⟨u,p6,by intro i hi; simp [u,w,v,Spec.set,show i ≠ 1 by omega,show i ≠ 5 by omega]⟩

private theorem dispatch_672 (r : Nat → UInt64) (hd : fs.length = 1)
    (a : r 6 = remWord s) (b : r 7 = 0xffffffffffffffff) (c : r 8 = farmTotal s)
    (out : r 9 = dest) (sp : r 10 = 0x200003000) (nz : farmTotal s ≠ 0)
    (h : Halts lean_farms.insns ⟨r,672,f::fs,e⟩ o) :
    ∃ z : UInt64, z.toNat = fractionNat s ∧ Returns lean_farms.insns f fs 0 (fractionEnv dest s e z) o := by
  by_cases zero : remWord s = 0
  · rw [halts_iff] at h
    simp [step,Src.get,jumpTaken,a,zero] at h
    refine ⟨0,by simp [fractionNat,zero],?_⟩
    simp only [fractionEnv,zero,ite_true]
    exact ret_zero _ out h
  · obtain ⟨u,path,keep⟩ := positive672 (fs := f::fs) (e := e) r a b zero
    obtain ⟨z,eqz,ret⟩ := call_at_678 u hd ((keep 6 (by decide)).trans a) ((keep 7 (by decide)).trans b)
      ((keep 8 (by decide)).trans c) ((keep 9 (by decide)).trans out) ((keep 10 (by decide)).trans sp) nz (residual path h)
    refine ⟨z,eqz,?_⟩
    simp only [fractionEnv,zero,ite_false]
    exact ret

theorem fraction_return (r : Nat → UInt64) (hd : fs.length = 1)
    (a : r 1 = remWord s) (b : r 2 = 0xffffffffffffffff) (c : r 3 = farmTotal s)
    (out : r 4 = dest) (sp : r 10 = 0x200003000) (nz : farmTotal s ≠ 0)
    (h : Halts lean_farms.insns ⟨r,667,f::fs,e⟩ o) :
    ∃ z : UInt64, z.toNat = fractionNat s ∧ Returns lean_farms.insns f fs 0 (fractionEnv dest s e z) o := by
  iterate 5 (rw [halts_iff] at h; simp [step,alu64,Src.get,jumpTaken,Spec.set,a,b,c,out,nz] at h)
  exact dispatch_672 (Spec.set (Spec.set (Spec.set (Spec.set r 6 (remWord s)) 7 0xffffffffffffffff) 8 (farmTotal s)) 9 dest) hd rfl rfl rfl rfl sp nz h
end FarmAudit.Guard.Staking.Fraction
