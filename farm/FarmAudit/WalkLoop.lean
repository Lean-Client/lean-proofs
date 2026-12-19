import FarmAudit.WalkCall

namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

/-- Loop variant is the remaining account count. The loop accepts either encoding. -/
theorem remaining_walk (n : Nat) (r : Nat → UInt64) (fs : List Frame) (e : SvmState)
    (cnt : (r 7).toNat = n) (room : fs.length + 1 < 64) :
    ∃ k v, Run k ⟨r,35,fs,e⟩ ⟨v,42,fs,e⟩ ∧ v 9 = skipV e (r 9) n ∧
      v 6 = r 6 ∧ v 8 = r 8 ∧ v 10 = r 10 := by
  induction n generalizing r with
  | zero =>
    have z : r 7 = 0 := UInt64.toNat_inj.mp cnt
    exact ⟨1,r,(Run.zero _).snoc (by simp only [step,lean_farms_35,Src.get,z]; rfl),rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    have nz : r 7 ≠ 0 := by intro h; rw [h] at cnt; exact Nat.noConfusion cnt
    have branch : jumpTaken 16 (r 7) 0 = false := beq_eq_false_iff_ne.mpr nz
    let a := set r 1 (r 9)
    have p1 : Run 1 ⟨r,35,fs,e⟩ ⟨r,36,fs,e⟩ := (Run.zero _).snoc (by
      simp only [step,lean_farms_35,Src.get,ite_true,branch,Bool.false_eq_true,ite_false])
    have p2 : Run 2 _ ⟨a,37,fs,e⟩ := p1.snoc (by simp only [step,lean_farms_36]; rfl)
    obtain ⟨j,b,call,val,h6,h7,h8,_,sp⟩ := invoke_cursor lean_farms_37 a fs e room
    let c := set b 1 (b 0)
    let d := set c 7 (b 7 + 0xffffffffffffffff)
    let q := set d 9 (b 0)
    change Run j ⟨a,37,fs,e⟩ ⟨b,38,fs,e⟩ at call
    have p3 := run_append p2 call
    have p4 : Run _ _ ⟨c,39,fs,e⟩ := p3.snoc (by simp only [step,lean_farms_38]; rfl)
    have p5 : Run _ _ ⟨d,40,fs,e⟩ := p4.snoc (by simp only [step,lean_farms_39]; rfl)
    have p6 : Run _ _ ⟨q,41,fs,e⟩ := p5.snoc (by simp only [step,lean_farms_40]; rfl)
    have p7 : Run _ _ ⟨q,35,fs,e⟩ := p6.snoc (by simp only [step,lean_farms_41])
    have dec : (q 7).toNat = n := by
      change (b 7 + 0xffffffffffffffff).toNat = n
      change b 7 = r 7 at h7
      rw [h7,UInt64.toNat_add,cnt]
      have bd := (r 7).toNat_lt
      change (n + 1 + 18446744073709551615) % (2 ^ 64) = n
      omega
    obtain ⟨l,v,tail,last,h6',h8',sp'⟩ := ih q dec
    exact ⟨_,v,run_append p7 tail,last.trans (congrArg (fun ptr => skipV e ptr n) val),
      h6'.trans h6,h8'.trans h8,sp'.trans sp⟩

end FarmAudit
