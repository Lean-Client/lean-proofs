import FarmAudit.PackInputs
namespace FarmAudit
open LeanSVM Spec Spec.Built

theorem movReg (pc dst src : Nat) (r : Nat → UInt64) (fs : List Frame) (e : SvmState)
    (ins : lean_farms.insns.getD pc .bad = .alu true 0xb0 dst (.reg src)) :
    step lean_farms.insns ⟨r,pc,fs,e⟩ = .running ⟨set r dst (r src),pc+1,fs,e⟩ := by
  simp only [step,ins]; rfl

theorem addImm (pc dst : Nat) (imm v : UInt64) (r : Nat → UInt64) (fs : List Frame) (e : SvmState)
    (ins : lean_farms.insns.getD pc .bad = .alu true 0 dst (.imm imm)) (sum : r dst + imm = v) :
    step lean_farms.insns ⟨r,pc,fs,e⟩ = .running ⟨set r dst v,pc+1,fs,e⟩ := by
  simp only [step,ins]
  change Out.running ⟨set r dst (r dst + imm),pc+1,fs,e⟩ = _
  rw [sum]

theorem loadWord (pc dst src : Nat) (off a val : UInt64) (r : Nat → UInt64) (fs : List Frame) (e : SvmState)
    (ins : lean_farms.insns.getD pc .bad = .load 8 dst src off) (addr : r src + off = a)
    (read : e.readU64 a = val) :
    step lean_farms.insns ⟨r,pc,fs,e⟩ = .running ⟨set r dst val,pc+1,fs,e⟩ := by
  simp only [step,ins]
  change Out.running ⟨set r dst (e.readU64 _),pc+1,fs,e⟩ = _
  rw [addr,read]

theorem storeWord (pc dst src : Nat) (off a val : UInt64) (r : Nat → UInt64) (fs : List Frame) (e : SvmState)
    (ins : lean_farms.insns.getD pc .bad = .store 8 dst (.reg src) off) (addr : r dst + off = a)
    (value : r src = val) :
    step lean_farms.insns ⟨r,pc,fs,e⟩ = .running ⟨r,pc+1,fs,e.writeU64 a val⟩ := by
  simp only [step,ins]
  change Out.running ⟨r,pc+1,fs,e.writeU64 (r dst + off) (r src)⟩ = _
  rw [addr,value]

/-- Expose the effects of a spill without expanding its byte implementation in later steps. -/
theorem spillFrame (pc dst src : Nat) (r : Nat → UInt64) (fs : List Frame)
    (off a val : UInt64) (e : SvmState)
    (ins : lean_farms.insns.getD pc .bad = .store 8 dst (.reg src) off)
    (addr : r dst + off = a) (value : r src = val)
    (agree : InputAgrees s e) (low : a.toNat + 8 ≤ 0x400000000) :
    ∃ t, step lean_farms.insns ⟨r,pc,fs,e⟩ = .running ⟨r,pc+1,fs,t⟩ ∧
      InputAgrees s t ∧ t.readU64 a = val ∧ ∀ p, Far p 8 a 8 → t.readU64 p = e.readU64 p :=
  ⟨_,storeWord pc dst src off a val r fs e ins addr value,input_spill agree _ _ low,
    Kit.readU64_writeU64_same _ _ _,fun _ far => r64_w64_far far⟩

end FarmAudit
