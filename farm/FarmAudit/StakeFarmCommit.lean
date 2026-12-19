import FarmAudit.StakeDepositSums
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser
attribute [local simp] step Src.get alu64 load store Spec.set

def Route.lastAddr : Route → UInt64 | .stale => 0x200001f50 | _ => 0x200001f30
def Route.last (k : Route) (s : SvmState) : UInt64 := match k with | .stale => farmLast s | _ => effectiveSlot s

theorem settled_fields (k : Route) (s e : SvmState) (fresh slow : Bool) (z v p : UInt64) :
    let t := settled k s e fresh slow z v p
    t.readU64 k.lastAddr = k.last s ∧ t.readU64 k.lowAddr = k.low s z ∧
    t.readU64 k.highAddr = k.high s ∧ t.readU64 k.dueAddr = p := by
  have oldLast : (k.memory s e fresh z).readU64 k.lastAddr = k.last s := by
    rw [memory_image]; apply image_word
    cases k <;> by_cases h : remWord s = 0 <;> simp only [Route.writes,h,ite_true,ite_false] <;> rfl
  obtain ⟨_,oldLo,oldHi⟩ := booked_words k s e fresh z
  refine ⟨(image_word _ _ _ ?_).trans oldLast,(image_word _ _ _ ?_).trans oldLo,
    (image_word _ _ _ ?_).trans oldHi,image_word _ _ _ ?_⟩
  all_goals cases k <;> cases fresh <;> cases slow <;> rfl

def farmRecord (s e : SvmState) (last lo hi total : UInt64) :=
  (((e.writeU64 (entry s 0+200) last).writeU64 (entry s 0+208) lo).writeU64 (entry s 0+216) hi).writeU64 (entry s 0+224) total

private theorem commit_stale (r : Nat → UInt64) (w : WindowRegs s r) (a2 : r 2 = newStake) (a3 : r 3 = newTotal)
    (prev : e.readU64 Route.stale.lastAddr = last) (low : e.readU64 Route.stale.lowAddr = lo) (high : e.readU64 Route.stale.highAddr = hi)
    (h : Halts lean_farms.insns ⟨r,Route.stale.joinPC+8,[f],e⟩ (.exit 0 after)) :
    ∃ u, WindowRegs s u ∧ u 2 = newStake ∧ Finishes ⟨u,Route.stale.joinPC+18,[f],
      (farmRecord s e last lo hi newTotal).writeU64 (entry s 1+88) 0x313030534f50464c⟩ after := by
  let p0 := Run.zero (Mach.mk r 1626 [f] e)
  let r0 := set r 5 last
  have p1 : Run 1 _ ⟨r0,1627,[f],e⟩ := p0.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff50 0x200001f50 last lean_farms_1626 (address_add _ _ _ w.stack rfl) (prev))
  let e0 := e.writeU64 (entry s 0 + 200) last
  have p2 : Run 2 _ ⟨r0,1628,[f],e0⟩ := p1.snoc (step_store _ _ _ _ _ 6 (.reg 5) 200 _ _ lean_farms_1627 (congrArg (· + 200) w.farm) rfl)
  let r1 := set r0 5 lo
  have p3 : Run 3 _ ⟨r1,1629,[f],e0⟩ := p2.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff48 0x200001f48 lo lean_farms_1628 (address_add _ _ _ w.stack rfl) ((r64_w64_far (by rw [LeanFarms.entry_zero]; unfold Far; decide : Far 0x200001f48 8 (entry s 0 + 200) 8)).trans (low)))
  let e1 := e0.writeU64 (entry s 0 + 208) lo
  have p4 : Run 4 _ ⟨r1,1630,[f],e1⟩ := p3.snoc (step_store _ _ _ _ _ 6 (.reg 5) 208 _ _ lean_farms_1629 (congrArg (· + 208) w.farm) rfl)
  let r2 := set r1 5 hi
  have p5 : Run 5 _ ⟨r2,1631,[f],e1⟩ := p4.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff40 0x200001f40 hi lean_farms_1630 (address_add _ _ _ w.stack rfl) ((r64_w64_far (by rw [LeanFarms.entry_zero]; unfold Far; decide : Far 0x200001f40 8 (entry s 0 + 208) 8)).trans ((r64_w64_far (by rw [LeanFarms.entry_zero]; unfold Far; decide : Far 0x200001f40 8 (entry s 0 + 200) 8)).trans (high))))
  let e2 := e1.writeU64 (entry s 0 + 216) hi
  have p6 : Run 6 _ ⟨r2,1632,[f],e2⟩ := p5.snoc (step_store _ _ _ _ _ 6 (.reg 5) 216 _ _ lean_farms_1631 (congrArg (· + 216) w.farm) rfl)
  let e3 := e2.writeU64 (entry s 0+224) newTotal
  have p7 : Run 7 _ ⟨r2,1633,[f],e3⟩ := p6.snoc (step_store _ _ _ _ _ 6 (.reg 3) 224 _ _ lean_farms_1632 (congrArg (· + 224) w.farm) a3)
  let u := set r2 5 0x313030534f50464c
  have p8 : Run 8 _ ⟨u,1635,[f],e3⟩ := p7.snoc (lddw_reg _ _ _ _ _ _ lean_farms_1633)
  have p9 := p8.snoc (step_store _ _ _ _ _ 7 (.reg 5) 88 (entry s 1+88) 0x313030534f50464c lean_farms_1635 (congrArg (· + 88) w.position) rfl)
  exact ⟨u,⟨w.farm,w.position,w.user,w.amount,w.stack⟩,a2,finish_tail p9 (halts_run h)⟩

private theorem commit_empty (r : Nat → UInt64) (w : WindowRegs s r) (a2 : r 2 = newStake) (a3 : r 3 = newTotal)
    (prev : e.readU64 Route.empty.lastAddr = last) (low : e.readU64 Route.empty.lowAddr = lo) (high : e.readU64 Route.empty.highAddr = hi)
    (h : Halts lean_farms.insns ⟨r,Route.empty.joinPC+8,[f],e⟩ (.exit 0 after)) :
    ∃ u, WindowRegs s u ∧ u 2 = newStake ∧ Finishes ⟨u,Route.empty.joinPC+18,[f],
      (farmRecord s e last lo hi newTotal).writeU64 (entry s 1+88) 0x313030534f50464c⟩ after := by
  let p0 := Run.zero (Mach.mk r 1546 [f] e)
  let r0 := set r 5 last
  have p1 : Run 1 _ ⟨r0,1547,[f],e⟩ := p0.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff30 0x200001f30 last lean_farms_1546 (address_add _ _ _ w.stack rfl) (prev))
  let e0 := e.writeU64 (entry s 0 + 200) last
  have p2 : Run 2 _ ⟨r0,1548,[f],e0⟩ := p1.snoc (step_store _ _ _ _ _ 6 (.reg 5) 200 _ _ lean_farms_1547 (congrArg (· + 200) w.farm) rfl)
  let r1 := set r0 5 lo
  have p3 : Run 3 _ ⟨r1,1549,[f],e0⟩ := p2.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff48 0x200001f48 lo lean_farms_1548 (address_add _ _ _ w.stack rfl) ((r64_w64_far (by rw [LeanFarms.entry_zero]; unfold Far; decide : Far 0x200001f48 8 (entry s 0 + 200) 8)).trans (low)))
  let e1 := e0.writeU64 (entry s 0 + 208) lo
  have p4 : Run 4 _ ⟨r1,1550,[f],e1⟩ := p3.snoc (step_store _ _ _ _ _ 6 (.reg 5) 208 _ _ lean_farms_1549 (congrArg (· + 208) w.farm) rfl)
  let r2 := set r1 5 hi
  have p5 : Run 5 _ ⟨r2,1551,[f],e1⟩ := p4.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff40 0x200001f40 hi lean_farms_1550 (address_add _ _ _ w.stack rfl) ((r64_w64_far (by rw [LeanFarms.entry_zero]; unfold Far; decide : Far 0x200001f40 8 (entry s 0 + 208) 8)).trans ((r64_w64_far (by rw [LeanFarms.entry_zero]; unfold Far; decide : Far 0x200001f40 8 (entry s 0 + 200) 8)).trans (high))))
  let e2 := e1.writeU64 (entry s 0 + 216) hi
  have p6 : Run 6 _ ⟨r2,1552,[f],e2⟩ := p5.snoc (step_store _ _ _ _ _ 6 (.reg 5) 216 _ _ lean_farms_1551 (congrArg (· + 216) w.farm) rfl)
  let e3 := e2.writeU64 (entry s 0+224) newTotal
  have p7 : Run 7 _ ⟨r2,1553,[f],e3⟩ := p6.snoc (step_store _ _ _ _ _ 6 (.reg 3) 224 _ _ lean_farms_1552 (congrArg (· + 224) w.farm) a3)
  let u := set r2 5 0x313030534f50464c
  have p8 : Run 8 _ ⟨u,1555,[f],e3⟩ := p7.snoc (lddw_reg _ _ _ _ _ _ lean_farms_1553)
  have p9 := p8.snoc (step_store _ _ _ _ _ 7 (.reg 5) 88 (entry s 1+88) 0x313030534f50464c lean_farms_1555 (congrArg (· + 88) w.position) rfl)
  exact ⟨u,⟨w.farm,w.position,w.user,w.amount,w.stack⟩,a2,finish_tail p9 (halts_run h)⟩

private theorem commit_simple (r : Nat → UInt64) (w : WindowRegs s r) (a2 : r 2 = newStake) (a3 : r 3 = newTotal)
    (prev : e.readU64 Route.simple.lastAddr = last) (low : e.readU64 Route.simple.lowAddr = lo) (high : e.readU64 Route.simple.highAddr = hi)
    (h : Halts lean_farms.insns ⟨r,Route.simple.joinPC+8,[f],e⟩ (.exit 0 after)) :
    ∃ u, WindowRegs s u ∧ u 2 = newStake ∧ Finishes ⟨u,Route.simple.joinPC+18,[f],
      (farmRecord s e last lo hi newTotal).writeU64 (entry s 1+88) 0x313030534f50464c⟩ after := by
  let p0 := Run.zero (Mach.mk r 1376 [f] e)
  let r0 := set r 5 last
  have p1 : Run 1 _ ⟨r0,1377,[f],e⟩ := p0.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff30 0x200001f30 last lean_farms_1376 (address_add _ _ _ w.stack rfl) (prev))
  let e0 := e.writeU64 (entry s 0 + 200) last
  have p2 : Run 2 _ ⟨r0,1378,[f],e0⟩ := p1.snoc (step_store _ _ _ _ _ 6 (.reg 5) 200 _ _ lean_farms_1377 (congrArg (· + 200) w.farm) rfl)
  let r1 := set r0 5 lo
  have p3 : Run 3 _ ⟨r1,1379,[f],e0⟩ := p2.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff18 0x200001f18 lo lean_farms_1378 (address_add _ _ _ w.stack rfl) ((r64_w64_far (by rw [LeanFarms.entry_zero]; unfold Far; decide : Far 0x200001f18 8 (entry s 0 + 200) 8)).trans (low)))
  let e1 := e0.writeU64 (entry s 0 + 208) lo
  have p4 : Run 4 _ ⟨r1,1380,[f],e1⟩ := p3.snoc (step_store _ _ _ _ _ 6 (.reg 5) 208 _ _ lean_farms_1379 (congrArg (· + 208) w.farm) rfl)
  let r2 := set r1 5 hi
  have p5 : Run 5 _ ⟨r2,1381,[f],e1⟩ := p4.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff38 0x200001f38 hi lean_farms_1380 (address_add _ _ _ w.stack rfl) ((r64_w64_far (by rw [LeanFarms.entry_zero]; unfold Far; decide : Far 0x200001f38 8 (entry s 0 + 208) 8)).trans ((r64_w64_far (by rw [LeanFarms.entry_zero]; unfold Far; decide : Far 0x200001f38 8 (entry s 0 + 200) 8)).trans (high))))
  let e2 := e1.writeU64 (entry s 0 + 216) hi
  have p6 : Run 6 _ ⟨r2,1382,[f],e2⟩ := p5.snoc (step_store _ _ _ _ _ 6 (.reg 5) 216 _ _ lean_farms_1381 (congrArg (· + 216) w.farm) rfl)
  let e3 := e2.writeU64 (entry s 0+224) newTotal
  have p7 : Run 7 _ ⟨r2,1383,[f],e3⟩ := p6.snoc (step_store _ _ _ _ _ 6 (.reg 3) 224 _ _ lean_farms_1382 (congrArg (· + 224) w.farm) a3)
  let u := set r2 5 0x313030534f50464c
  have p8 : Run 8 _ ⟨u,1385,[f],e3⟩ := p7.snoc (lddw_reg _ _ _ _ _ _ lean_farms_1383)
  have p9 := p8.snoc (step_store _ _ _ _ _ 7 (.reg 5) 88 (entry s 1+88) 0x313030534f50464c lean_farms_1385 (congrArg (· + 88) w.position) rfl)
  exact ⟨u,⟨w.farm,w.position,w.user,w.amount,w.stack⟩,a2,finish_tail p9 (halts_run h)⟩

private theorem commit_carry (r : Nat → UInt64) (w : WindowRegs s r) (a2 : r 2 = newStake) (a3 : r 3 = newTotal)
    (prev : e.readU64 Route.carry.lastAddr = last) (low : e.readU64 Route.carry.lowAddr = lo) (high : e.readU64 Route.carry.highAddr = hi)
    (h : Halts lean_farms.insns ⟨r,Route.carry.joinPC+8,[f],e⟩ (.exit 0 after)) :
    ∃ u, WindowRegs s u ∧ u 2 = newStake ∧ Finishes ⟨u,Route.carry.joinPC+18,[f],
      (farmRecord s e last lo hi newTotal).writeU64 (entry s 1+88) 0x313030534f50464c⟩ after := by
  let p0 := Run.zero (Mach.mk r 1466 [f] e)
  let r0 := set r 5 last
  have p1 : Run 1 _ ⟨r0,1467,[f],e⟩ := p0.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff30 0x200001f30 last lean_farms_1466 (address_add _ _ _ w.stack rfl) (prev))
  let e0 := e.writeU64 (entry s 0 + 200) last
  have p2 : Run 2 _ ⟨r0,1468,[f],e0⟩ := p1.snoc (step_store _ _ _ _ _ 6 (.reg 5) 200 _ _ lean_farms_1467 (congrArg (· + 200) w.farm) rfl)
  let r1 := set r0 5 lo
  have p3 : Run 3 _ ⟨r1,1469,[f],e0⟩ := p2.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff08 0x200001f08 lo lean_farms_1468 (address_add _ _ _ w.stack rfl) ((r64_w64_far (by rw [LeanFarms.entry_zero]; unfold Far; decide : Far 0x200001f08 8 (entry s 0 + 200) 8)).trans (low)))
  let e1 := e0.writeU64 (entry s 0 + 208) lo
  have p4 : Run 4 _ ⟨r1,1470,[f],e1⟩ := p3.snoc (step_store _ _ _ _ _ 6 (.reg 5) 208 _ _ lean_farms_1469 (congrArg (· + 208) w.farm) rfl)
  let r2 := set r1 5 hi
  have p5 : Run 5 _ ⟨r2,1471,[f],e1⟩ := p4.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff18 0x200001f18 hi lean_farms_1470 (address_add _ _ _ w.stack rfl) ((r64_w64_far (by rw [LeanFarms.entry_zero]; unfold Far; decide : Far 0x200001f18 8 (entry s 0 + 208) 8)).trans ((r64_w64_far (by rw [LeanFarms.entry_zero]; unfold Far; decide : Far 0x200001f18 8 (entry s 0 + 200) 8)).trans (high))))
  let e2 := e1.writeU64 (entry s 0 + 216) hi
  have p6 : Run 6 _ ⟨r2,1472,[f],e2⟩ := p5.snoc (step_store _ _ _ _ _ 6 (.reg 5) 216 _ _ lean_farms_1471 (congrArg (· + 216) w.farm) rfl)
  let e3 := e2.writeU64 (entry s 0+224) newTotal
  have p7 : Run 7 _ ⟨r2,1473,[f],e3⟩ := p6.snoc (step_store _ _ _ _ _ 6 (.reg 3) 224 _ _ lean_farms_1472 (congrArg (· + 224) w.farm) a3)
  let u := set r2 5 0x313030534f50464c
  have p8 : Run 8 _ ⟨u,1475,[f],e3⟩ := p7.snoc (lddw_reg _ _ _ _ _ _ lean_farms_1473)
  have p9 := p8.snoc (step_store _ _ _ _ _ 7 (.reg 5) 88 (entry s 1+88) 0x313030534f50464c lean_farms_1475 (congrArg (· + 88) w.position) rfl)
  exact ⟨u,⟨w.farm,w.position,w.user,w.amount,w.stack⟩,a2,finish_tail p9 (halts_run h)⟩

theorem commit_farm (k : Route) (r : Nat → UInt64) (w : WindowRegs s r) (a2 : r 2 = newStake) (a3 : r 3 = newTotal)
    (prev : e.readU64 k.lastAddr = last) (low : e.readU64 k.lowAddr = lo) (high : e.readU64 k.highAddr = hi)
    (h : Halts lean_farms.insns ⟨r,k.joinPC+8,[f],e⟩ (.exit 0 after)) :
    ∃ u, WindowRegs s u ∧ u 2 = newStake ∧ Finishes ⟨u,k.joinPC+18,[f],
      (farmRecord s e last lo hi newTotal).writeU64 (entry s 1+88) 0x313030534f50464c⟩ after := by
  cases k
  · exact commit_stale r w a2 a3 prev low high h
  · exact commit_empty r w a2 a3 prev low high h
  · exact commit_simple r w a2 a3 prev low high h
  · exact commit_carry r w a2 a3 prev low high h

end FarmAudit.Guard.Staking
