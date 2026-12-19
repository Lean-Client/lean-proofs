import FarmAudit.AccrualLocals
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser

abbrev farmRate (s : SvmState) := s.readU64 (entry s 0+168)
abbrev farmLast (s : SvmState) := s.readU64 (entry s 0+200)
abbrev farmTotal (s : SvmState) := s.readU64 (entry s 0+224)
abbrev elapsedWord (s : SvmState) := effectiveSlot s - farmLast s
abbrev emissionWord (s : SvmState) := farmRate s * elapsedWord s

/-- Successful unsigned divide-back identifies the unwrapped natural product. -/
theorem exact_product (a b : UInt64) (test : a * b / a = b) :
    (a * b).toNat = a.toNat * b.toNat := by
  have low := Nat.div_mul_le_self (a * b).toNat a.toNat
  have quotient := congrArg UInt64.toNat test
  rw [UInt64.toNat_div] at quotient
  rw [quotient,Nat.mul_comm] at low
  exact Nat.le_antisymm (by rw [UInt64.toNat_mul]; exact Nat.mod_le ..) low

structure BeforeAccrue (s : SvmState) (r : Nat → UInt64) (fs : List Frame) (e : SvmState) : Prop where
  sp : r 10 = 0x200002000
  pos : r 7 = entry s 1
  farm : r 6 = entry s 0
  accLow : r 9 = s.readU64 (entry s 0+208)
  accHigh : e.readU64 0x200001eb0 = s.readU64 (entry s 0+216)
  total : e.readU64 0x200001ea8 = farmTotal s
  effective : e.readU64 0x200001ea0 = effectiveSlot s
  last : e.readU64 0x200001ec0 = farmLast s
  returns : fs.map Frame.ret = [147]
  input : InputAgrees s e
  handler : e.cpiHandler = s.cpiHandler

private theorem overflow_reject (r : Nat → UInt64) (ret : fs.map Frame.ret = [147])
    (ok : Finishes ⟨r,1106,fs,e⟩ after) : False := by
  obtain ⟨_,halt⟩ := ok
  have h := runI_halts halt
  cases fs with
  | nil => cases ret
  | cons f fs =>
    obtain ⟨rt,tail⟩ := List.cons.inj ret
    obtain rfl := List.map_eq_nil_iff.mp tail
    iterate 3 (rw [halts_iff] at h; simp [step,Spec.set,rt] at h)

/-- The instruction immediately after the successful overflow test, or the zero-rate store. -/
theorem product_path (r : Nat → UInt64) (nz : farmRate s ≠ 0)
    (regRate : r 2 = farmRate s) (regLast : r 5 = farmLast s)
    (ctx : BeforeAccrue s r fs e) (ok : Finishes ⟨r,845,fs,e⟩ after) :
    ∃ n u, Run n ⟨r,845,fs,e⟩ ⟨u,856,fs,e⟩ ∧
      u 3 = emissionWord s ∧ (emissionWord s).toNat = (farmRate s).toNat * (elapsedWord s).toNat ∧
      (∀ i, 6 ≤ i → u i = r i) := by
  have path := Run.zero (Mach.mk r 845 fs e)
  have ad : r 10 + 0xfffffffffffffea0 = 0x200001ea0 := by rw [ctx.sp]; decide
  let a := Spec.set r 1 (effectiveSlot s)
  have pa : Run 1 _ ⟨a,846,fs,e⟩ := path.snoc (loadWord 845 1 10 _ _ _ _ _ _ lean_farms_845 ad ctx.effective)
  let b := Spec.set a 1 (elapsedWord s)
  have pb : Run 2 _ ⟨b,847,fs,e⟩ := pa.snoc (by simp [step,Src.get,alu64,a,b,Spec.set,regLast])
  let c := Spec.set b 3 (farmRate s)
  have pc : Run 3 _ ⟨c,848,fs,e⟩ := pb.snoc (by simp [step,Src.get,alu64,c,b,a,Spec.set,regRate])
  let d := Spec.set c 3 (emissionWord s)
  have pd : Run 4 _ ⟨d,849,fs,e⟩ := pc.snoc (by simp [step,Src.get,alu64,d,c,b,a,Spec.set])
  have pd' : Run 5 _ ⟨d,850,fs,e⟩ := pd.snoc (by simp [step,Src.get,jumpTaken,d,c,b,a,Spec.set,regRate,nz])
  let v := Spec.set d 0 (emissionWord s)
  have pv : Run 6 _ ⟨v,851,fs,e⟩ := pd'.snoc (by simp [step,Src.get,alu64,v,d,Spec.set])
  let q := emissionWord s / farmRate s
  let w := Spec.set v 0 q
  have pw : Run 7 _ ⟨w,852,fs,e⟩ := pv.snoc (by simp [step,Src.get,alu64,w,v,d,c,b,a,Spec.set,regRate,nz,q])
  let u := Spec.set w 2 q
  have pu : Run 8 _ ⟨u,853,fs,e⟩ := pw.snoc (by simp [step,Src.get,alu64,u,w,Spec.set])
  have p855 : Run 9 _ ⟨u,855,fs,e⟩ := pu.snoc (by simp [step])
  have comparison : q = elapsedWord s := by
    apply Classical.byContradiction
    intro no
    have bad : Run 10 _ ⟨u,1106,fs,e⟩ := p855.snoc (by simp [step,Src.get,jumpTaken,u,w,v,d,c,b,Spec.set,no])
    exact overflow_reject u ctx.returns (finish_tail bad ok)
  have done_ : Run 10 _ ⟨u,856,fs,e⟩ := p855.snoc (by simp [step,Src.get,jumpTaken,u,w,v,d,c,b,Spec.set,comparison])
  refine ⟨_,u,done_,rfl,exact_product _ _ comparison,?_⟩
  intro i hi
  simp [u,w,v,d,c,b,a,Spec.set,show i ≠ 0 by omega,show i ≠ 1 by omega,
    show i ≠ 2 by omega,show i ≠ 3 by omega]
end FarmAudit.Guard
