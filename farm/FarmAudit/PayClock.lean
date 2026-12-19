import FarmAudit.PayWire
namespace FarmAudit.Guard.Pay
open LeanSVM Spec Spec.Built FarmSafety Parser

private def clockImage (e : SvmState) : SvmState :=
  ((((e.writeU64 0x200001fd8 e.slot).writeU64 0x200001fe0 e.epochStartTimestamp).writeU64
    0x200001fe8 e.epoch).writeU64 0x200001ff0 e.leaderScheduleEpoch).writeU64 0x200001ff8 e.unixTimestamp

private theorem clock_step (r : Nat → UInt64) (addr : r 1 = 0x200001fd8) :
    step lean_farms.insns ⟨r,823,fs,e⟩ = .running ⟨Spec.set r 0 0,824,fs,clockImage e⟩ := by
  simp only [step,lean_farms_823]
  rw [show syscall 0xd56b5fe9 r e = some (0,clockImage e) by
    simp [syscall,sysGetClock,addr,clockImage]]
private theorem clock_read (e : SvmState) : (clockImage e).readU64 0x200001fd8 = e.slot := by
  unfold clockImage
  iterate 4 rw [r64_w64_far (by unfold Far; decide)]
  exact Kit.readU64_writeU64_same ..
private theorem clock_inputs (same : InputAgrees s e) : InputAgrees s (clockImage e) := by
  unfold clockImage
  iterate 5 apply input_spill _ _ _ (by decide)
  exact same

/-- The real get-clock syscall has succeeded and its result has been read from the stack. -/
theorem read_claim_clock (r : Nat → UInt64) (mintRegion : InRegion (entry s 5)) (atPos : AtIdentity .claim s e r f) :
    ∃ v, Run 11 ⟨r,815,[f],e⟩ v ∧ ClockState s v ∧ Wire s v.env ∧ v.reg 8 = paid s := by
  obtain ⟨ret,ag,slot,handler,sp,saved⟩ := atPos
  obtain ⟨farm,pos,_,dest,vault,mint,auth,token,_⟩ := saved
  let r0 := Spec.set r 0 (e.readU8 (r 6+96)).toUInt64
  have p0 : Run 1 _ ⟨r0,816,[f],e⟩ := (Run.zero (Mach.mk r 815 [f] e)).snoc
    (by simp only [step,lean_farms_815]; rfl)
  obtain ⟨e1,st1,a1,bump,away⟩ := spillFrame 816 10 0 r0 [f] _ 0x200001ef0 (r0 0) e
    lean_farms_816 (by change r 10+_ = _; rw [sp]; decide) rfl ag (by decide)
  have p1 := p0.snoc st1
  let r2 := Spec.set r0 8 (e1.readU64 (r 6+232))
  have p2 : Run 3 _ ⟨r2,818,[f],e1⟩ := p1.snoc (loadWord 817 8 6 _ _ _ _ _ _ lean_farms_817 rfl rfl)
  let r3 := Spec.set r2 0 (entry s 5)
  have p3 : Run 4 _ ⟨r3,819,[f],e1⟩ := p2.snoc (loadWord 818 0 10 _ 0x200001eb8 _ _ _ _ lean_farms_818
    (by change r 10+_ = _; rw [sp]; decide) ((away _ (by unfold Far; decide)).trans mint))
  let r4 := Spec.set r3 0 (e1.readU8 (r3 0+132)).toUInt64
  have p4 : Run 5 _ ⟨r4,820,[f],e1⟩ := p3.snoc (by simp only [step,lean_farms_819]; rfl)
  obtain ⟨e2,st2,a2,decimals,away2⟩ := spillFrame 820 10 0 r4 [f] _ 0x200001ed0 (r4 0) e1
    lean_farms_820 (by change r 10+_ = _; rw [sp]; decide) rfl a1 (by decide)
  have p5 := p4.snoc st2
  let r6 := Spec.set r4 1 (r4 10)
  have p6 : Run 7 _ ⟨r6,822,[f],e2⟩ := p5.snoc (movReg 821 1 10 _ _ _ lean_farms_821)
  let r7 := Spec.set r6 1 0x200001fd8
  have p7 : Run 8 _ ⟨r7,823,[f],e2⟩ := p6.snoc (addImm 822 1 _ _ _ _ _ lean_farms_822
    (by change r 10+_ = _; rw [sp]; decide))
  let r8 := Spec.set r7 0 0
  have p8 : Run 9 _ ⟨r8,824,[f],clockImage e2⟩ := p7.snoc (clock_step _ rfl)
  let r9 := Spec.set r8 1 (r8 0)
  have p9 : Run 10 _ ⟨r9,825,[f],clockImage e2⟩ := p8.snoc (movReg _ _ _ _ _ _ lean_farms_824)
  let rr := Spec.set r9 1 (e2.slot)
  have path : Run 11 _ ⟨rr,826,[f],clockImage e2⟩ := p9.snoc (loadWord 825 1 10 _ 0x200001fd8 _ _ _ _
    lean_farms_825 (by change r 10+_ = _; rw [sp]; decide) (clock_read e2))
  have clk := (Clock.run_keeps_slot p7).trans slot
  have farmRegion : InRegion (entry s 0) := by rw [LeanFarms.entry_zero]; unfold InRegion; decide
  have bp : e.readU8 (r 6+96) = s.readU8 (entry s 0+96) := farm ▸ input_flag ag farmRegion 96 (by decide)
  have dec := input_flag a1 mintRegion 132 (by decide)
  have w : Wire s e2 := by
    intro i
    cases i <;> dsimp [Arg.addr,Arg.value]
    · rw [away2 _ (by unfold Far; decide),away _ (by unfold Far; decide)]; exact vault
    · rw [away2 _ (by unfold Far; decide),away _ (by unfold Far; decide)]; exact mint
    · rw [away2 _ (by unfold Far; decide),away _ (by unfold Far; decide)]; exact dest
    · rw [away2 _ (by unfold Far; decide),away _ (by unfold Far; decide)]; exact auth
    · rw [away2 _ (by unfold Far; decide),away _ (by unfold Far; decide)]; exact token
    · exact decimals.trans (congrArg UInt8.toUInt64 dec)
    · rw [away2 _ (by unfold Far; decide)]; exact bump.trans (congrArg UInt8.toUInt64 bp)
  have cw : Wire s (clockImage e2) := by
    unfold clockImage
    iterate 5 apply Wire.write _ (by intro i; cases i <;> unfold Far <;> decide)
    exact w
  have pd : e1.readU64 (r 6+232) = paid s := by
    rw [farm]
    apply Kit.readU64_congr
    intro j hj
    apply a1
    have sm := UInt64.lt_iff_toNat_lt.mp hj
    change j.toNat < 8 at sm
    rw [LeanFarms.entry_zero,UInt64.toNat_add,UInt64.toNat_add]
    change 0x400000000 ≤ ((0x400000008+232)%(2^64)+j.toNat)%(2^64)
    omega
  exact ⟨_,path,⟨rfl,by change [f.ret] = [147]; exact congrArg (fun k => [k]) ret,
    clk,farm,pos,sp,clock_inputs a2,(run_keeps_handler path).trans handler⟩,cw,pd⟩
end FarmAudit.Guard.Pay
