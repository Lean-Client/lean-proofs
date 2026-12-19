import FarmAudit.MarkerRegs
import FarmAudit.SetupFirst

namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

structure PackInputs (s e : SvmState) (r : Nat → UInt64) : Prop where
  sp : r 10 = 0x200001000
  farm : e.readU64 0x200000fb8 = entry s 0
  pos : e.readU64 0x200000f98 = entry s 1
  owner : e.readU64 0x200000fa0 = entry s 2
  dest : e.readU64 0x200000fb0 = entry s 3
  vault : r 8 = entry s 4
  mint : r 6 = entry s 5
  auth : e.readU64 0x200000fa8 = entry s 6
  token : e.readU64 0x200000f90 = entry s 7
  pid : e.readU64 0x200000fc0 = dataPtr s + dataLen s

theorem from_tag_to_pack {pid p d : Key} {c : Chain} {s e : SvmState}
    (call : ExitCall LeanFarms.adapter pid c s p d) (r : Nat → UInt64)
    (sv : SavedAccounts s e r) (first : e.readU64 0x200000fb8 = entry s 0)
    (ptr : r 9 = entry s (count s)) (len : r 7 = dataLen s)
    (agree : InputAgrees s e) (region : 0x400000000 ≤ (dataPtr s).toNat) :
    ∃ u e', Run 12 ⟨r,89,[],e⟩ ⟨u,110,[],e'⟩ ∧ PackInputs s e' u ∧ InputAgrees s e' := by
  obtain ⟨hlen, htag⟩ := call_wire call
  have h7 := len.trans hlen
  let x := r 9 + 8
  have hx : x = dataPtr s := congrArg (· + 8) ptr
  let r₁ := set r 0 (r 9)
  let r₂ := set r₁ 0 x
  let e₁ := e.writeU64 (r 10 + 0xffffffffffffffc8) x
  let r₃ := set r₂ 0 (x + r 7)
  let e₂ := e₁.writeU64 (r 10 + 0xffffffffffffffc0) (x + r 7)
  have keep : InputAgrees s e₂ := by
    dsimp only [e₂,e₁]
    rw [sv.sp]
    exact input_spill (input_spill agree _ _ (by decide)) _ _ (by decide)
  have mem : e₂.mem x = 3 := hx ▸ (keep _ region).trans htag
  have a : Run 1 ⟨r,89,[],e⟩ ⟨r,93,[],e⟩ := by
    apply (Run.zero _).snoc
    simp only [step, lean_farms_89, Src.get, h7]
    rfl
  have b : Run 2 _ ⟨r₁,94,[],e⟩ := a.snoc (by simp only [step,lean_farms_93]; rfl)
  have f : Run 3 _ ⟨r₂,95,[],e⟩ := b.snoc (by simp only [step,lean_farms_94]; rfl)
  have g : Run 4 _ ⟨r₂,96,[],e₁⟩ := f.snoc (by simp only [step,lean_farms_95]; rfl)
  have h : Run 5 _ ⟨r₃,97,[],e₁⟩ := g.snoc (by simp only [step,lean_farms_96]; rfl)
  have k : Run 6 _ ⟨r₃,98,[],e₂⟩ := h.snoc (by simp only [step,lean_farms_97]; rfl)
  let dst := set r₃ 1 (e₂.mem x).toUInt64
  have l : Run 7 _ ⟨dst,99,[],e₂⟩ := k.snoc (by simp only [step,lean_farms_98]; rfl)
  have tag : dst 1 = 3 := by change (e₂.mem x).toUInt64 = 3; rw [mem]; rfl
  obtain ⟨j0,j1,j2,j3,j4⟩ := exit_dispatch dst [] e₂ tag h7
  have path := (((((l.snoc j0).snoc j1).snoc j2).snoc j3).snoc j4)
  have farWord (a : UInt64) (h0 : Far a 8 0x200000fc0 8) (h1 : Far a 8 0x200000fc8 8) :
      e₂.readU64 a = e.readU64 a := by
    dsimp only [e₂,e₁]
    rw [sv.sp]
    change ((e.writeU64 0x200000fc8 x).writeU64 0x200000fc0 _).readU64 a = _
    rw [r64_w64_far h0,r64_w64_far h1]
  refine ⟨dst,e₂,path,⟨sv.sp,?_,?_,?_,?_,sv.a4,sv.a5,?_,?_,?_⟩,keep⟩
  · exact (farWord _ (by unfold Far; decide) (by unfold Far; decide)).trans first
  · exact (farWord _ (by unfold Far; decide) (by unfold Far; decide)).trans sv.a1
  · exact (farWord _ (by unfold Far; decide) (by unfold Far; decide)).trans sv.a2
  · exact (farWord _ (by unfold Far; decide) (by unfold Far; decide)).trans sv.a3
  · exact (farWord _ (by unfold Far; decide) (by unfold Far; decide)).trans sv.a6
  · exact (farWord _ (by unfold Far; decide) (by unfold Far; decide)).trans sv.a7
  · dsimp only [e₂]; rw [sv.sp]
    change (e₁.writeU64 0x200000fc0 _).readU64 0x200000fc0 = _
    rw [Kit.readU64_writeU64_same,hx,len]

end FarmAudit
