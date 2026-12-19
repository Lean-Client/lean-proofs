import FarmAudit.StakeWindowMemory
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser

private theorem get_clock (r : Nat → UInt64) (ptr : r 1 = 0x200001fd0) :
    step lean_farms.insns ⟨r,1273,fs,e⟩ =
      .running ⟨Spec.set r 0 0,1274,fs,image e (clockWrites e)⟩ := by
  simp only [step,lean_farms_1273]
  rw [show syscall 0xd56b5fe9 r (e) = some (0,image e (clockWrites e)) by
    simp [syscall,sysGetClock,ptr,clockWrites,image,StackWrite.put]]

theorem read_clock (r : Nat → UInt64) (rg : InRegion (entry s 5)) (ag : InputAgrees s e)
    (rt : Runtime s e) (w : WindowRegs s r) (flag : e.readU64 0x200001ff8 = flagWord fresh)
    (mint : e.readU64 0x200001f80 = entry s 5) :
    ∃ u, Run 12 ⟨r,1264,fs,e⟩ ⟨u,1276,fs,withClock s e fresh⟩ ∧ u 1 = s.slot ∧ WindowRegs s u := by
  have sp := w.stack
  let a := Spec.set r 0 (flagWord fresh)
  have p : Run 1 _ ⟨a,1265,fs,e⟩ := (Run.zero (Mach.mk r 1264 fs e)).snoc
    (loadWord _ _ _ _ _ _ _ _ _ lean_farms_1264 (by rw [sp]; decide) flag)
  let e1 := e.writeU64 0x200001f70 (flagWord fresh)
  have p1 : Run 2 _ ⟨a,1266,fs,e1⟩ := p.snoc (storeWord _ _ _ _ _ _ _ _ _ lean_farms_1265 (by change r 10+_ = _; rw [sp]; decide) rfl)
  have ag1 : InputAgrees s e1 := input_spill ag _ _ (by decide)
  let b := Spec.set a 0 (farmTotal s)
  have p2 : Run 3 _ ⟨b,1267,fs,e1⟩ := p1.snoc (loadWord _ _ _ _ _ _ _ _ _ lean_farms_1266
    (congrArg (· + 224) w.farm) (input_farm ag1 _ (by decide)))
  let e2 := e1.writeU64 0x200001f60 (farmTotal s)
  have p3 : Run 4 _ ⟨b,1268,fs,e2⟩ := p2.snoc (storeWord _ _ _ _ _ _ _ _ _ lean_farms_1267 (by change r 10+_ = _; rw [sp]; decide) rfl)
  have mint2 : e2.readU64 0x200001f80 = entry s 5 :=
    (image_word e _ [.word 0x200001f60 (farmTotal s),.word 0x200001f70 (flagWord fresh)] rfl).trans mint
  let c := Spec.set b 0 (entry s 5)
  have p4 : Run 5 _ ⟨c,1269,fs,e2⟩ := p3.snoc (loadWord _ _ _ _ _ _ _ _ _ lean_farms_1268 (by change r 10+_ = _; rw [sp]; decide) mint2)
  have ag2 : InputAgrees s e2 := input_spill ag1 _ _ (by decide)
  let d := Spec.set c 0 (stakeDecimals s)
  have p5 : Run 6 _ ⟨d,1270,fs,e2⟩ := p4.snoc (by
    simp only [step,lean_farms_1269]
    change Out.running ⟨Spec.set c 0 (e2.readU8 (entry s 5+132)).toUInt64,1270,fs,e2⟩ = _
    rw [input_flag ag2 rg 132 (by decide)])
  have p6 : Run 7 _ ⟨d,1271,fs,withPrep s e fresh⟩ := p5.snoc
    (storeWord _ _ _ _ _ _ _ _ _ lean_farms_1270 (by change r 10+_ = _; rw [sp]; decide) rfl)
  let g := Spec.set d 1 (d 10)
  have p7 : Run 8 _ ⟨g,1272,fs,_⟩ := p6.snoc (movReg _ _ _ _ _ _ lean_farms_1271)
  let k := Spec.set g 1 0x200001fd0
  have p8 : Run 9 _ ⟨k,1273,fs,_⟩ := p7.snoc (addImm _ _ _ _ _ _ _ lean_farms_1272 (by change r 10+_ = _; rw [sp]; decide))
  have p9 := p8.snoc (get_clock k rfl)
  have p10 := p9.snoc (movReg _ _ _ _ _ _ lean_farms_1274)
  have now : (withClock s e fresh).readU64 0x200001fd0 = s.slot :=
    (image_word (withPrep s e fresh) _ (clockWrites e) (v := e.slot) rfl).trans rt.slot
  have p11 := p10.snoc (loadWord _ _ _ _ _ _ _ _ _ lean_farms_1275
    (by change r 10+_ = _; rw [sp]; decide) now)
  exact ⟨_,p11,rfl,⟨w.farm,w.position,w.user,w.amount,w.stack⟩⟩

end FarmAudit.Guard.Staking
