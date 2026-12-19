import FarmAudit.StakeTransferLayout
set_option maxRecDepth 12000
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser
theorem vector_carry (hm : Machine s pid) (full : ∀ i < 8, Full s i) (ag : InputAgrees s e) (cd : CallerData s e)
    (r : Nat → UInt64) (w : WindowRegs s r) (a2 : r 2 = amt)
    (low : e.readU64 Route.carry.lowAddr = lo) (high : e.readU64 Route.carry.highAddr = hi)
    (paid : e.readU64 Route.carry.dueAddr = due)
    (tail : Finishes ⟨r,1476,[f],(farmRecord s e last lo hi total).writeU64 (entry s 1+88) 0x313030534f50464c⟩ after) :
    Ready Route.carry s e after f last lo hi total amt due := by
  let ws0 := headerWords last lo hi total
  let p0 := Run.zero (Mach.mk r 1476 [f] (recordImage s e ws0))
  let u1476 := set r 3 (s.readU64 (entry s 0+8))
  have p1 : Run 1 _ ⟨u1476,1477,[f],recordImage s e ws0⟩ := p0.snoc (step_load _ _ _ _ _ 3 6 0x8 (entry s 0+8) (s.readU64 (entry s 0+8)) lean_farms_1476 (congrArg (· + 0x8) w.farm) ((read_record hm full (.acct 0 8) ws0 (v := e.readU64 (entry s 0+8)) rfl).trans (record_word ag ((hm.laid.2 0 (Nat.le_of_lt (full 0 (by decide)).1)).1) 0x8 (by decide))))
  let u1477 := set u1476 4 (s.readU64 (entry s 0+16))
  have p2 : Run 2 _ ⟨u1477,1478,[f],recordImage s e ws0⟩ := p1.snoc (step_load _ _ _ _ _ 4 6 0x10 (entry s 0+16) (s.readU64 (entry s 0+16)) lean_farms_1477 (congrArg (· + 0x10) w.farm) ((read_record hm full (.acct 0 16) ws0 (v := e.readU64 (entry s 0+16)) rfl).trans (record_word ag ((hm.laid.2 0 (Nat.le_of_lt (full 0 (by decide)).1)).1) 0x10 (by decide))))
  let u1478 := set u1477 1 (s.readU64 (entry s 0+24))
  have p3 : Run 3 _ ⟨u1478,1479,[f],recordImage s e ws0⟩ := p2.snoc (step_load _ _ _ _ _ 1 6 0x18 (entry s 0+24) (s.readU64 (entry s 0+24)) lean_farms_1478 (congrArg (· + 0x18) w.farm) ((read_record hm full (.acct 0 24) ws0 (v := e.readU64 (entry s 0+24)) rfl).trans (record_word ag ((hm.laid.2 0 (Nat.le_of_lt (full 0 (by decide)).1)).1) 0x18 (by decide))))
  let u1479 := set u1478 0 (s.readU64 (entry s 0+32))
  have p4 : Run 4 _ ⟨u1479,1480,[f],recordImage s e ws0⟩ := p3.snoc (step_load _ _ _ _ _ 0 6 0x20 (entry s 0+32) (s.readU64 (entry s 0+32)) lean_farms_1479 (congrArg (· + 0x20) w.farm) ((read_record hm full (.acct 0 32) ws0 (v := e.readU64 (entry s 0+32)) rfl).trans (record_word ag ((hm.laid.2 0 (Nat.le_of_lt (full 0 (by decide)).1)).1) 0x20 (by decide))))
  let ws1480 : List RecordWrite := ((.frame 0x200001f38),s.readU64 (entry s 0+32)) :: ws0
  have p5 : Run 5 _ ⟨u1479,1481,[f],recordImage s e ws1480⟩ := p4.snoc (step_store _ _ _ _ _ 10 (.reg 0) 0xffffffffffffff38 (0x200001f38) (s.readU64 (entry s 0+32)) lean_farms_1480 (address_add _ _ _ w.stack rfl) (rfl))
  let ws1481 : List RecordWrite := ((.acct 1 96),s.readU64 (entry s 0+8)) :: ws1480
  have p6 : Run 6 _ ⟨u1479,1482,[f],recordImage s e ws1481⟩ := p5.snoc (step_store _ _ _ _ _ 7 (.reg 3) 0x60 (entry s 1+96) (s.readU64 (entry s 0+8)) lean_farms_1481 (congrArg (· + 0x60) w.position) (rfl))
  let ws1482 : List RecordWrite := ((.acct 1 104),s.readU64 (entry s 0+16)) :: ws1481
  have p7 : Run 7 _ ⟨u1479,1483,[f],recordImage s e ws1482⟩ := p6.snoc (step_store _ _ _ _ _ 7 (.reg 4) 0x68 (entry s 1+104) (s.readU64 (entry s 0+16)) lean_farms_1482 (congrArg (· + 0x68) w.position) (rfl))
  let ws1483 : List RecordWrite := ((.acct 1 112),s.readU64 (entry s 0+24)) :: ws1482
  have p8 : Run 8 _ ⟨u1479,1484,[f],recordImage s e ws1483⟩ := p7.snoc (step_store _ _ _ _ _ 7 (.reg 1) 0x70 (entry s 1+112) (s.readU64 (entry s 0+24)) lean_farms_1483 (congrArg (· + 0x70) w.position) (rfl))
  let u1484 := set u1479 5 (s.readU64 (entry s 0+32))
  have p9 : Run 9 _ ⟨u1484,1485,[f],recordImage s e ws1483⟩ := p8.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff38 (0x200001f38) (s.readU64 (entry s 0+32)) lean_farms_1484 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f38) ws1483 (v := s.readU64 (entry s 0+32)) rfl)))
  let ws1485 : List RecordWrite := ((.acct 1 120),s.readU64 (entry s 0+32)) :: ws1483
  have p10 : Run 10 _ ⟨u1484,1486,[f],recordImage s e ws1485⟩ := p9.snoc (step_store _ _ _ _ _ 7 (.reg 5) 0x78 (entry s 1+120) (s.readU64 (entry s 0+32)) lean_farms_1485 (congrArg (· + 0x78) w.position) (rfl))
  let u1486 := set u1484 1 (s.readU64 (entry s 2+8))
  have p11 : Run 11 _ ⟨u1486,1487,[f],recordImage s e ws1485⟩ := p10.snoc (step_load _ _ _ _ _ 1 8 0x8 (entry s 2+8) (s.readU64 (entry s 2+8)) lean_farms_1486 (congrArg (· + 0x8) w.user) ((read_record hm full (.acct 2 8) ws1485 (v := e.readU64 (entry s 2+8)) rfl).trans (record_word ag ((hm.laid.2 2 (Nat.le_of_lt (full 2 (by decide)).1)).1) 0x8 (by decide))))
  let u1487 := set u1486 3 (s.readU64 (entry s 2+16))
  have p12 : Run 12 _ ⟨u1487,1488,[f],recordImage s e ws1485⟩ := p11.snoc (step_load _ _ _ _ _ 3 8 0x10 (entry s 2+16) (s.readU64 (entry s 2+16)) lean_farms_1487 (congrArg (· + 0x10) w.user) ((read_record hm full (.acct 2 16) ws1485 (v := e.readU64 (entry s 2+16)) rfl).trans (record_word ag ((hm.laid.2 2 (Nat.le_of_lt (full 2 (by decide)).1)).1) 0x10 (by decide))))
  let u1488 := set u1487 4 (s.readU64 (entry s 2+24))
  have p13 : Run 13 _ ⟨u1488,1489,[f],recordImage s e ws1485⟩ := p12.snoc (step_load _ _ _ _ _ 4 8 0x18 (entry s 2+24) (s.readU64 (entry s 2+24)) lean_farms_1488 (congrArg (· + 0x18) w.user) ((read_record hm full (.acct 2 24) ws1485 (v := e.readU64 (entry s 2+24)) rfl).trans (record_word ag ((hm.laid.2 2 (Nat.le_of_lt (full 2 (by decide)).1)).1) 0x18 (by decide))))
  let u1489 := set u1488 0 (s.readU64 (entry s 2+32))
  have p14 : Run 14 _ ⟨u1489,1490,[f],recordImage s e ws1485⟩ := p13.snoc (step_load _ _ _ _ _ 0 8 0x20 (entry s 2+32) (s.readU64 (entry s 2+32)) lean_farms_1489 (congrArg (· + 0x20) w.user) ((read_record hm full (.acct 2 32) ws1485 (v := e.readU64 (entry s 2+32)) rfl).trans (record_word ag ((hm.laid.2 2 (Nat.le_of_lt (full 2 (by decide)).1)).1) 0x20 (by decide))))
  let ws1490 : List RecordWrite := ((.frame 0x200001f28),s.readU64 (entry s 2+32)) :: ws1485
  have p15 : Run 15 _ ⟨u1489,1491,[f],recordImage s e ws1490⟩ := p14.snoc (step_store _ _ _ _ _ 10 (.reg 0) 0xffffffffffffff28 (0x200001f28) (s.readU64 (entry s 2+32)) lean_farms_1490 (address_add _ _ _ w.stack rfl) (rfl))
  let ws1491 : List RecordWrite := ((.acct 1 128),s.readU64 (entry s 2+8)) :: ws1490
  have p16 : Run 16 _ ⟨u1489,1492,[f],recordImage s e ws1491⟩ := p15.snoc (step_store _ _ _ _ _ 7 (.reg 1) 0x80 (entry s 1+128) (s.readU64 (entry s 2+8)) lean_farms_1491 (congrArg (· + 0x80) w.position) (rfl))
  let ws1492 : List RecordWrite := ((.acct 1 136),s.readU64 (entry s 2+16)) :: ws1491
  have p17 : Run 17 _ ⟨u1489,1493,[f],recordImage s e ws1492⟩ := p16.snoc (step_store _ _ _ _ _ 7 (.reg 3) 0x88 (entry s 1+136) (s.readU64 (entry s 2+16)) lean_farms_1492 (congrArg (· + 0x88) w.position) (rfl))
  let ws1493 : List RecordWrite := ((.acct 1 144),s.readU64 (entry s 2+24)) :: ws1492
  have p18 : Run 18 _ ⟨u1489,1494,[f],recordImage s e ws1493⟩ := p17.snoc (step_store _ _ _ _ _ 7 (.reg 4) 0x90 (entry s 1+144) (s.readU64 (entry s 2+24)) lean_farms_1493 (congrArg (· + 0x90) w.position) (rfl))
  let u1494 := set u1489 5 (s.readU64 (entry s 2+32))
  have p19 : Run 19 _ ⟨u1494,1495,[f],recordImage s e ws1493⟩ := p18.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff28 (0x200001f28) (s.readU64 (entry s 2+32)) lean_farms_1494 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f28) ws1493 (v := s.readU64 (entry s 2+32)) rfl)))
  let ws1495 : List RecordWrite := ((.acct 1 152),s.readU64 (entry s 2+32)) :: ws1493
  have p20 : Run 20 _ ⟨u1494,1496,[f],recordImage s e ws1495⟩ := p19.snoc (step_store _ _ _ _ _ 7 (.reg 5) 0x98 (entry s 1+152) (s.readU64 (entry s 2+32)) lean_farms_1495 (congrArg (· + 0x98) w.position) (rfl))
  let ws1496 : List RecordWrite := ((.acct 1 160),amt) :: ws1495
  have p21 : Run 21 _ ⟨u1494,1497,[f],recordImage s e ws1496⟩ := p20.snoc (step_store _ _ _ _ _ 7 (.reg 2) 0xa0 (entry s 1+160) (amt) lean_farms_1496 (congrArg (· + 0xa0) w.position) (a2))
  let u1497 := set u1494 5 (lo)
  have p22 : Run 22 _ ⟨u1497,1498,[f],recordImage s e ws1496⟩ := p21.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff08 (0x200001f08) (lo) lean_farms_1497 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f08) ws1496 (v := e.readU64 (0x200001f08)) rfl).trans (low)))
  let ws1498 : List RecordWrite := ((.acct 1 168),lo) :: ws1496
  have p23 : Run 23 _ ⟨u1497,1499,[f],recordImage s e ws1498⟩ := p22.snoc (step_store _ _ _ _ _ 7 (.reg 5) 0xa8 (entry s 1+168) (lo) lean_farms_1498 (congrArg (· + 0xa8) w.position) (rfl))
  let u1499 := set u1497 5 (hi)
  have p24 : Run 24 _ ⟨u1499,1500,[f],recordImage s e ws1498⟩ := p23.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff18 (0x200001f18) (hi) lean_farms_1499 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f18) ws1498 (v := e.readU64 (0x200001f18)) rfl).trans (high)))
  let ws1500 : List RecordWrite := ((.acct 1 176),hi) :: ws1498
  have p25 : Run 25 _ ⟨u1499,1501,[f],recordImage s e ws1500⟩ := p24.snoc (step_store _ _ _ _ _ 7 (.reg 5) 0xb0 (entry s 1+176) (hi) lean_farms_1500 (congrArg (· + 0xb0) w.position) (rfl))
  let u1501 := set u1499 5 (due)
  have p26 : Run 26 _ ⟨u1501,1502,[f],recordImage s e ws1500⟩ := p25.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff20 (0x200001f20) (due) lean_farms_1501 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f20) ws1500 (v := e.readU64 (0x200001f20)) rfl).trans (paid)))
  let ws1502 : List RecordWrite := ((.acct 1 184),due) :: ws1500
  have p27 : Run 27 _ ⟨u1501,1503,[f],recordImage s e ws1502⟩ := p26.snoc (step_store _ _ _ _ _ 7 (.reg 5) 0xb8 (entry s 1+184) (due) lean_farms_1502 (congrArg (· + 0xb8) w.position) (rfl))
  let u1503 := set u1501 2 (0x200002000)
  have p28 : Run 28 _ ⟨u1503,1504,[f],recordImage s e ws1502⟩ := p27.snoc (step_mov _ _ _ _ 2 (.reg 10) (0x200002000) lean_farms_1503 (w.stack))
  let u1504 := set u1503 2 (0x200001f90)
  have p29 : Run 29 _ ⟨u1504,1505,[f],recordImage s e ws1502⟩ := p28.snoc (addImm 1504 2 0xffffffffffffff90 0x200001f90 u1503 [f] (recordImage s e ws1502) lean_farms_1504 (address_add 0x200002000 0xffffffffffffff90 0x200001f90 (show u1503 2 = 0x200002000 from rfl) (by decide)))
  let u1505 := set u1504 0 (entry s 3)
  have p30 : Run 30 _ ⟨u1505,1506,[f],recordImage s e ws1502⟩ := p29.snoc (step_load _ _ _ _ _ 0 10 0xffffffffffffff68 (0x200001f68) (entry s 3) lean_farms_1505 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f68) ws1502 (v := e.readU64 (0x200001f68)) rfl).trans (cd.source)))
  let ws1506 : List RecordWrite := ((.frame 0x200001f90),entry s 3) :: ws1502
  have p31 : Run 31 _ ⟨u1505,1507,[f],recordImage s e ws1506⟩ := p30.snoc (step_store _ _ _ _ _ 10 (.reg 0) 0xffffffffffffff90 (0x200001f90) (entry s 3) lean_farms_1506 (address_add _ _ _ w.stack rfl) (rfl))
  let u1507 := set u1505 0 (entry s 5)
  have p32 : Run 32 _ ⟨u1507,1508,[f],recordImage s e ws1506⟩ := p31.snoc (step_load _ _ _ _ _ 0 10 0xffffffffffffff80 (0x200001f80) (entry s 5) lean_farms_1507 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f80) ws1506 (v := e.readU64 (0x200001f80)) rfl).trans (cd.mint)))
  let ws1508 : List RecordWrite := ((.frame 0x200001f98),entry s 5) :: ws1506
  have p33 : Run 33 _ ⟨u1507,1509,[f],recordImage s e ws1508⟩ := p32.snoc (step_store _ _ _ _ _ 10 (.reg 0) 0xffffffffffffff98 (0x200001f98) (entry s 5) lean_farms_1508 (address_add _ _ _ w.stack rfl) (rfl))
  let u1509 := set u1507 0 (entry s 4)
  have p34 : Run 34 _ ⟨u1509,1510,[f],recordImage s e ws1508⟩ := p33.snoc (step_load _ _ _ _ _ 0 10 0xffffffffffffff88 (0x200001f88) (entry s 4) lean_farms_1509 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f88) ws1508 (v := e.readU64 (0x200001f88)) rfl).trans (cd.vault)))
  let ws1510 : List RecordWrite := ((.frame 0x200001fa0),entry s 4) :: ws1508
  have p35 : Run 35 _ ⟨u1509,1511,[f],recordImage s e ws1510⟩ := p34.snoc (step_store _ _ _ _ _ 10 (.reg 0) 0xffffffffffffffa0 (0x200001fa0) (entry s 4) lean_farms_1510 (address_add _ _ _ w.stack rfl) (rfl))
  let ws1511 : List RecordWrite := ((.frame 0x200001fa8),entry s 2) :: ws1510
  have p36 : Run 36 _ ⟨u1509,1512,[f],recordImage s e ws1511⟩ := p35.snoc (step_store _ _ _ _ _ 10 (.reg 8) 0xffffffffffffffa8 (0x200001fa8) (entry s 2) lean_farms_1511 (address_add _ _ _ w.stack rfl) (w.user))
  let u1512 := set u1509 1 (entry s 7)
  have p37 : Run 37 _ ⟨u1512,1513,[f],recordImage s e ws1511⟩ := p36.snoc (step_load _ _ _ _ _ 1 10 0xffffffffffffff78 (0x200001f78) (entry s 7) lean_farms_1512 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f78) ws1511 (v := e.readU64 (0x200001f78)) rfl).trans (cd.token)))
  let u1513 := set u1512 3 (deposit s)
  have p38 : Run 38 _ ⟨u1513,1514,[f],recordImage s e ws1511⟩ := p37.snoc (step_mov _ _ _ _ 3 (.reg 9) (deposit s) lean_farms_1513 (w.amount))
  let u1514 := set u1513 4 (stakeDecimals s)
  have p39 : Run 39 _ ⟨u1514,1515,[f],recordImage s e ws1511⟩ := p38.snoc (step_load _ _ _ _ _ 4 10 0xffffffffffffff58 (0x200001f58) (stakeDecimals s) lean_farms_1514 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f58) ws1511 (v := e.readU64 (0x200001f58)) rfl).trans (cd.decimals)))
  let u1515 := set u1514 5 (0x0)
  have p40 : Run 40 _ ⟨u1515,1516,[f],recordImage s e ws1511⟩ := p39.snoc (step_mov _ _ _ _ 5 (.imm 0x0) (0x0) lean_farms_1515 (rfl))
  exact ⟨u1515,rfl,rfl,rfl,rfl,rfl,w.user,w.amount,w.stack,finish_tail p40 tail⟩
end FarmAudit.Guard.Staking
