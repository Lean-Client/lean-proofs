import FarmAudit.PayReturn
namespace FarmAudit.Guard.Pay
open LeanSVM Spec Spec.Built FarmSafety Parser

def booked (s e : SvmState) (slot lo hi total : UInt64) : SvmState :=
  let farm := entry s 0
  let pos := entry s 1
  let t := ((e.writeU64 (farm+200) slot).writeU64 (farm+208) lo).writeU64 (farm+216) hi
  let t := (t.writeU64 (farm+232) total).writeU64 (pos+168) lo
  (t.writeU64 (pos+176) hi).writeU64 (pos+184) 0

def BookedVisit (s after : SvmState) : Prop :=
  ∃ (r : Nat → UInt64) (pc : Nat) (g : Frame) (e : SvmState) (slot lo hi total : UInt64),
    pc ∈ [921,994,1055,1119] ∧ g.ret = 147 ∧ r 10 = 0x200002000 ∧ r 6 = entry s 0 ∧ r 7 = entry s 1 ∧
    (r 3).toNat = owed s ∧ total.toNat = (paid s).toNat + owed s ∧
    slot.toNat = bookedSlot s ∧ limbValue lo hi = sourceAccumulator s ∧ Wire s e ∧
    InputAgrees s e ∧ e.cpiHandler = s.cpiHandler ∧
    Halts lean_farms.insns ⟨r,pc,[g],booked s e slot lo hi total⟩ (.exit 0 after)

theorem stack_read_after_account (e : SvmState) (base off v a : UInt64)
    (region : InRegion base) (small : off.toNat ≤ 232) (stack : a.toNat+8 ≤ 0x400000000) :
    (e.writeU64 (base+off) v).readU64 a = e.readU64 a := by
  apply r64_w64_far
  obtain ⟨l,u⟩ := region
  unfold Far
  rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bad1106 (r : Nat → UInt64) (gr : g.ret = 147)
    (h : Halts lean_farms.insns ⟨r,1106,[g],e⟩ (.exit 0 after)) : False := by
  iterate 3 (rw [halts_iff] at h; simp [step,Spec.set,gr] at h)

theorem take_checked (pc : Nat) (ins : lean_farms.insns.getD pc .bad = .jmp true 0x20 8 (.reg 1) 1106)
    (r : Nat → UInt64) (gr : g.ret=147) (h : Halts lean_farms.insns ⟨r,pc,[g],e⟩ (.exit 0 after)) :
    r 8 ≤ r 1 ∧ Halts lean_farms.insns ⟨r,pc+1,[g],e⟩ (.exit 0 after) := by
  rw [halts_iff] at h
  by_cases gt : r 8 > r 1
  · have yes : jumpTaken 32 (r 8) (r 1) = true := decide_eq_true gt
    simp only [step,ins,Src.get,ite_true,yes] at h
    exact False.elim (bad1106 _ gr h)
  · have no : jumpTaken 32 (r 8) (r 1) = false := decide_eq_false gt
    simp only [step,ins,Src.get,ite_true,no,Bool.false_eq_true,ite_false] at h
    exact ⟨UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_gt (fun n => gt (UInt64.lt_iff_toNat_lt.mpr n))),h⟩

theorem take1105 (r : Nat → UInt64) (gr : g.ret=147) (h : Halts lean_farms.insns ⟨r,1105,[g],e⟩ (.exit 0 after)) :
    r 8 ≤ r 1 ∧ Halts lean_farms.insns ⟨r,1109,[g],e⟩ (.exit 0 after) := by
  rw [halts_iff] at h
  by_cases le : r 8 ≤ r 1
  · have yes : jumpTaken 176 (r 8) (r 1) = true := decide_eq_true le
    simp only [step,lean_farms_1105,Src.get,ite_true,yes] at h
    exact ⟨le,h⟩
  · have no : jumpTaken 176 (r 8) (r 1) = false := decide_eq_false le
    simp only [step,lean_farms_1105,Src.get,ite_true,no,Bool.false_eq_true,ite_false] at h
    exact False.elim (bad1106 _ gr h)
end FarmAudit.Guard.Pay
