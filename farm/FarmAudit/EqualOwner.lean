import FarmAudit.OwnerCompare
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

private theorem key_bytes_preserved (agree : InputAgrees s e) (reg : InRegion base)
    (off : UInt64) (small : off.toNat ≤ 80) :
    Kit.bytesAt e.mem (base+off) 32 = Kit.bytesAt s.mem (base+off) 32 := by
  apply LeanFarms.bytesAt_eq_iff.mpr
  intro j hj
  apply agree
  obtain ⟨lo,hi⟩ := reg
  rw [UInt64.toNat_add,UInt64.toNat_add,UInt64.toNat_ofNat']
  omega

/-- The ownership premise is about the loaded chain. Key equality then holds
    in the *current* machine, including after the entry and handler spills. -/
theorem owner_keys (machine : Machine s pid) (call : ExitCall LeanFarms.adapter pid c s p d)
    (loads : Loads c s) (owned : (c (farmOf LeanFarms.adapter c p)).owner = pid)
    (agree : InputAgrees s e) :
    Kit.key e (entry s 0 + 40) = Kit.key e (dataPtr s + dataLen s) := by
  have full : Full s 0 := call.full 0 (by decide)
  have left := (LeanFarms.ld_owner loads full).symm
  have idFarm : keyAt s (entry s 0) = farmOf LeanFarms.adapter c p := call.farm
  rw [idFarm,owned] at left
  have right : Kit.bytesAt s.mem (dataPtr s + dataLen s) 32 = pid := machine.program
  apply LeanFarms.key_eq_iff.mpr
  have rg0 : InRegion (entry s 0) := (machine.laid.2 0 (Nat.zero_le _)).1
  have rgEnd : InRegion (entry s (count s)) := (machine.laid.2 _ (Nat.le_refl _)).1
  have endPtr : dataPtr s + dataLen s = entry s (count s) + 9 := by
    rw [(call_wire call).1]; unfold dataPtr; rw [UInt64.add_assoc]; rfl
  rw [key_bytes_preserved agree rg0 40 (by decide), endPtr, key_bytes_preserved agree rgEnd 9 (by decide), ←endPtr]
  exact left.trans right.symm

/-- Equal keys follow the four matching word branches of the deployed comparator. -/
theorem compare_equal (r : Nat → UInt64) (e : SvmState) (f : Frame) (fs : List Frame)
    (eq : Kit.key e (r 1) = Kit.key e (r 2)) :
    ∃ m, Run 16 ⟨r,209,f::fs,e⟩ m ∧ m.pc = f.ret ∧ m.frames = fs ∧ m.env = e ∧
      m.reg 0 = 1 ∧ m.reg 6 = f.r6 ∧ m.reg 7 = f.r7 ∧ m.reg 8 = f.r8 ∧ m.reg 9 = f.r9 ∧ m.reg 10 = f.r10 := by
  simp only [Kit.key,Prod.mk.injEq] at eq
  obtain ⟨w0,w8,w16,w24⟩ := eq
  have begin := Run.zero (Mach.mk r 209 (f::fs) e)
  let r209 := set r 3 (e.readU64 (r 1))
  have p209 : Run _ _ ⟨r209,210,f::fs,e⟩ := begin.snoc (loadWord 209 3 1 0 _ _ r _ e lean_farms_209 (UInt64.add_zero _) rfl)
  let r210 := set r209 4 (e.readU64 (r 2))
  have p210 : Run _ _ ⟨r210,211,f::fs,e⟩ := p209.snoc (loadWord 210 4 2 0 _ _ r209 _ e lean_farms_210 (UInt64.add_zero _) rfl)
  let r211 := set r210 5 1
  have p211 : Run _ _ ⟨r211,212,f::fs,e⟩ := p210.snoc (by simp only [step,lean_farms_211]; rfl)
  have j212 : jumpTaken 16 (r211 3) (r211 4) = true := by
    change (_ == _) = true
    exact beq_iff_eq.mpr w0
  have p212 : Run _ _ ⟨r211,214,f::fs,e⟩ := p211.snoc (by simp only [step,lean_farms_212,Src.get,ite_true,j212])
  have j214 : jumpTaken 16 (r211 3) (r211 4) = true := by
    change (_ == _) = true
    exact beq_iff_eq.mpr w0
  have p214 : Run _ _ ⟨r211,217,f::fs,e⟩ := p212.snoc (by simp only [step,lean_farms_214,Src.get,ite_true,j214])
  let r217 := set r211 3 (e.readU64 (r 1 + 8))
  have p217 : Run _ _ ⟨r217,218,f::fs,e⟩ := p214.snoc (loadWord 217 3 1 8 _ _ r211 _ e lean_farms_217 rfl rfl)
  let r218 := set r217 4 (e.readU64 (r 2 + 8))
  have p218 : Run _ _ ⟨r218,219,f::fs,e⟩ := p217.snoc (loadWord 218 4 2 8 _ _ r217 _ e lean_farms_218 rfl rfl)
  have j219 : jumpTaken 16 (r218 3) (r218 4) = true := by
    change (_ == _) = true
    exact beq_iff_eq.mpr w8
  have p219 : Run _ _ ⟨r218,222,f::fs,e⟩ := p218.snoc (by simp only [step,lean_farms_219,Src.get,ite_true,j219])
  let r222 := set r218 3 (e.readU64 (r 1 + 16))
  have p222 : Run _ _ ⟨r222,223,f::fs,e⟩ := p219.snoc (loadWord 222 3 1 16 _ _ r218 _ e lean_farms_222 rfl rfl)
  let r223 := set r222 4 (e.readU64 (r 2 + 16))
  have p223 : Run _ _ ⟨r223,224,f::fs,e⟩ := p222.snoc (loadWord 223 4 2 16 _ _ r222 _ e lean_farms_223 rfl rfl)
  have j224 : jumpTaken 16 (r223 3) (r223 4) = true := by
    change (_ == _) = true
    exact beq_iff_eq.mpr w16
  have p224 : Run _ _ ⟨r223,227,f::fs,e⟩ := p223.snoc (by simp only [step,lean_farms_224,Src.get,ite_true,j224])
  let r227 := set r223 1 (e.readU64 (r 1 + 24))
  have p227 : Run _ _ ⟨r227,228,f::fs,e⟩ := p224.snoc (loadWord 227 1 1 24 _ _ r223 _ e lean_farms_227 rfl rfl)
  let r228 := set r227 2 (e.readU64 (r 2 + 24))
  have p228 : Run _ _ ⟨r228,229,f::fs,e⟩ := p227.snoc (loadWord 228 2 2 24 _ _ r227 _ e lean_farms_228 rfl rfl)
  let r229 := set r228 0 1
  have p229 : Run _ _ ⟨r229,230,f::fs,e⟩ := p228.snoc (by simp only [step,lean_farms_229]; rfl)
  have j230 : jumpTaken 16 (r229 1) (r229 2) = true := by
    change (_ == _) = true
    exact beq_iff_eq.mpr w24
  have p230 : Run _ _ ⟨r229,232,f::fs,e⟩ := p229.snoc (by simp only [step,lean_farms_230,Src.get,ite_true,j230])
  let v := set (set (set (set (set r229 6 f.r6) 7 f.r7) 8 f.r8) 9 f.r9) 10 f.r10
  have last : Run 16 _ ⟨v,f.ret,fs,e⟩ := p230.snoc (by simp only [step,lean_farms_232]; rfl)
  exact ⟨_,last,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end FarmAudit
