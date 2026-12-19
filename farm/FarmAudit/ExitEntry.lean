import FarmAudit.ExitDispatch
import LeanFarms.Model
import Spec.Far

namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

theorem run_append (ab : Run i a b) (bc : Run j b c) : Run (i+j) a c := by
  induction bc with
  | zero => exact ab
  | snoc _ h ih => exact (ih ab).snoc h

theorem call_wire {pid p d : Key} {c : Chain} {s : SvmState}
    (call : ExitCall LeanFarms.adapter pid c s p d) :
    dataLen s = 1 ∧ s.mem (dataPtr s) = 3 := by
  constructor
  · exact UInt64.toNat_inj.mp call.dataLen
  · have h := call.data 0 (by decide)
    rwa [show (0 : Nat).toUInt64 = 0 from rfl, UInt64.add_zero] at h

/-- Registers refer to the original call layout; only the tag byte must still agree.
    The fixed r10 is the entry frame's stack pointer for this ELF. -/
theorem call_to_handler {pid p d : Key} {c : Chain} {s : SvmState}
    (call : ExitCall LeanFarms.adapter pid c s p d)
    (r : Nat → UInt64) (frames : List Frame) (env : SvmState)
    (ptr : r 9 = entry s (count s)) (len : r 7 = dataLen s)
    (sp : r 10 = 0x200001000) (inRegion : 0x400000000 ≤ (dataPtr s).toNat)
    (tagFrame : env.mem (dataPtr s) = s.mem (dataPtr s))
    (room : frames.length + 1 < 64) :
    ∃ m, Run 28 ⟨r, 89, frames, env⟩ m ∧ m.pc = 502 ∧ m.frames.head?.map Frame.ret = some 126 := by
  obtain ⟨hlen, htag⟩ := call_wire call
  have h7 := len.trans hlen
  let x := r 9 + 8
  have hx : x = dataPtr s := congrArg (· + 8) ptr
  let r₁ := set r 0 (r 9)
  let r₂ := set r₁ 0 x
  let e₁ := env.writeU64 (r 10 + 0xffffffffffffffc8) x
  let r₃ := set r₂ 0 (x + r 7)
  let e₂ := e₁.writeU64 (r 10 + 0xffffffffffffffc0) (x + r 7)
  have mem : e₂.mem x = 3 := by
    dsimp only [e₂, e₁]
    rw [sp]
    have far (a : UInt64) (ha : a.toNat + 8 ≤ 0x400000000) :
        ∀ j < 8, x ≠ a + UInt64.ofNat j := by
      intro j hj eq
      have he := congrArg UInt64.toNat eq
      rw [hx, UInt64.toNat_add, UInt64.toNat_ofNat'] at he
      omega
    rw [mem_w64_far _ _ _ _ (far _ (by decide)),
        mem_w64_far _ _ _ _ (far _ (by decide))]
    exact hx ▸ tagFrame.trans htag
  have a : Run 1 ⟨r,89,frames,env⟩ ⟨r,93,frames,env⟩ := by
    apply (Run.zero _).snoc
    simp only [step, lean_farms_89, Src.get, h7]
    rfl
  have b : Run 2 _ ⟨r₁,94,frames,env⟩ := a.snoc (by simp only [step,lean_farms_93]; rfl)
  have f : Run 3 _ ⟨r₂,95,frames,env⟩ := b.snoc (by simp only [step,lean_farms_94]; rfl)
  have g : Run 4 _ ⟨r₂,96,frames,e₁⟩ := f.snoc (by simp only [step,lean_farms_95]; rfl)
  have h : Run 5 _ ⟨r₃,97,frames,e₁⟩ := g.snoc (by simp only [step,lean_farms_96]; rfl)
  have k : Run 6 _ ⟨r₃,98,frames,e₂⟩ := h.snoc (by simp only [step,lean_farms_97]; rfl)
  let dst := set r₃ 1 (e₂.mem x).toUInt64
  have l : Run 7 _ ⟨dst,99,frames,e₂⟩ := k.snoc (by simp only [step,lean_farms_98]; rfl)
  have tag : dst 1 = 3 := by change (e₂.mem x).toUInt64 = 3; rw [mem]; rfl
  obtain ⟨m,rest,pc,ret⟩ := exit_reaches_handler dst frames e₂ tag h7 room
  exact ⟨m,run_append l rest,pc,ret⟩

end FarmAudit
