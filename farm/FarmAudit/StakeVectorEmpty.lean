import FarmAudit.StakeTransferLayout
set_option maxRecDepth 12000
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser
theorem vector_empty (hm : Machine s pid) (full : ∀ i < 8, Full s i) (ag : InputAgrees s e) (cd : CallerData s e)
    (r : Nat → UInt64) (w : WindowRegs s r) (a2 : r 2 = amt)
    (low : e.readU64 Route.empty.lowAddr = lo) (high : e.readU64 Route.empty.highAddr = hi)
    (paid : e.readU64 Route.empty.dueAddr = due)
    (tail : Finishes ⟨r,1556,[f],(farmRecord s e last lo hi total).writeU64 (entry s 1+88) 0x313030534f50464c⟩ after) :
    Ready Route.empty s e after f last lo hi total amt due := by
  let ws0 := headerWords last lo hi total
  let p0 := Run.zero (Mach.mk r 1556 [f] (recordImage s e ws0))
  let u1556 := set r 3 (s.readU64 (entry s 0+8))
  have p1 : Run 1 _ ⟨u1556,1557,[f],recordImage s e ws0⟩ := p0.snoc (step_load _ _ _ _ _ 3 6 0x8 (entry s 0+8) (s.readU64 (entry s 0+8)) lean_farms_1556 (congrArg (· + 0x8) w.farm) ((read_record hm full (.acct 0 8) ws0 (v := e.readU64 (entry s 0+8)) rfl).trans (record_word ag ((hm.laid.2 0 (Nat.le_of_lt (full 0 (by decide)).1)).1) 0x8 (by decide))))
  let u1557 := set u1556 4 (s.readU64 (entry s 0+16))
  have p2 : Run 2 _ ⟨u1557,1558,[f],recordImage s e ws0⟩ := p1.snoc (step_load _ _ _ _ _ 4 6 0x10 (entry s 0+16) (s.readU64 (entry s 0+16)) lean_farms_1557 (congrArg (· + 0x10) w.farm) ((read_record hm full (.acct 0 16) ws0 (v := e.readU64 (entry s 0+16)) rfl).trans (record_word ag ((hm.laid.2 0 (Nat.le_of_lt (full 0 (by decide)).1)).1) 0x10 (by decide))))
  let u1558 := set u1557 1 (s.readU64 (entry s 0+24))
  have p3 : Run 3 _ ⟨u1558,1559,[f],recordImage s e ws0⟩ := p2.snoc (step_load _ _ _ _ _ 1 6 0x18 (entry s 0+24) (s.readU64 (entry s 0+24)) lean_farms_1558 (congrArg (· + 0x18) w.farm) ((read_record hm full (.acct 0 24) ws0 (v := e.readU64 (entry s 0+24)) rfl).trans (record_word ag ((hm.laid.2 0 (Nat.le_of_lt (full 0 (by decide)).1)).1) 0x18 (by decide))))
  let u1559 := set u1558 0 (s.readU64 (entry s 0+32))
  have p4 : Run 4 _ ⟨u1559,1560,[f],recordImage s e ws0⟩ := p3.snoc (step_load _ _ _ _ _ 0 6 0x20 (entry s 0+32) (s.readU64 (entry s 0+32)) lean_farms_1559 (congrArg (· + 0x20) w.farm) ((read_record hm full (.acct 0 32) ws0 (v := e.readU64 (entry s 0+32)) rfl).trans (record_word ag ((hm.laid.2 0 (Nat.le_of_lt (full 0 (by decide)).1)).1) 0x20 (by decide))))
  let ws1560 : List RecordWrite := ((.frame 0x200001f18),s.readU64 (entry s 0+32)) :: ws0
  have p5 : Run 5 _ ⟨u1559,1561,[f],recordImage s e ws1560⟩ := p4.snoc (step_store _ _ _ _ _ 10 (.reg 0) 0xffffffffffffff18 (0x200001f18) (s.readU64 (entry s 0+32)) lean_farms_1560 (address_add _ _ _ w.stack rfl) (rfl))
  let ws1561 : List RecordWrite := ((.acct 1 96),s.readU64 (entry s 0+8)) :: ws1560
  have p6 : Run 6 _ ⟨u1559,1562,[f],recordImage s e ws1561⟩ := p5.snoc (step_store _ _ _ _ _ 7 (.reg 3) 0x60 (entry s 1+96) (s.readU64 (entry s 0+8)) lean_farms_1561 (congrArg (· + 0x60) w.position) (rfl))
  let ws1562 : List RecordWrite := ((.acct 1 104),s.readU64 (entry s 0+16)) :: ws1561
  have p7 : Run 7 _ ⟨u1559,1563,[f],recordImage s e ws1562⟩ := p6.snoc (step_store _ _ _ _ _ 7 (.reg 4) 0x68 (entry s 1+104) (s.readU64 (entry s 0+16)) lean_farms_1562 (congrArg (· + 0x68) w.position) (rfl))
  let ws1563 : List RecordWrite := ((.acct 1 112),s.readU64 (entry s 0+24)) :: ws1562
  have p8 : Run 8 _ ⟨u1559,1564,[f],recordImage s e ws1563⟩ := p7.snoc (step_store _ _ _ _ _ 7 (.reg 1) 0x70 (entry s 1+112) (s.readU64 (entry s 0+24)) lean_farms_1563 (congrArg (· + 0x70) w.position) (rfl))
  let u1564 := set u1559 5 (s.readU64 (entry s 0+32))
  have p9 : Run 9 _ ⟨u1564,1565,[f],recordImage s e ws1563⟩ := p8.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff18 (0x200001f18) (s.readU64 (entry s 0+32)) lean_farms_1564 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f18) ws1563 (v := s.readU64 (entry s 0+32)) rfl)))
  let ws1565 : List RecordWrite := ((.acct 1 120),s.readU64 (entry s 0+32)) :: ws1563
  have p10 : Run 10 _ ⟨u1564,1566,[f],recordImage s e ws1565⟩ := p9.snoc (step_store _ _ _ _ _ 7 (.reg 5) 0x78 (entry s 1+120) (s.readU64 (entry s 0+32)) lean_farms_1565 (congrArg (· + 0x78) w.position) (rfl))
  let u1566 := set u1564 1 (s.readU64 (entry s 2+8))
  have p11 : Run 11 _ ⟨u1566,1567,[f],recordImage s e ws1565⟩ := p10.snoc (step_load _ _ _ _ _ 1 8 0x8 (entry s 2+8) (s.readU64 (entry s 2+8)) lean_farms_1566 (congrArg (· + 0x8) w.user) ((read_record hm full (.acct 2 8) ws1565 (v := e.readU64 (entry s 2+8)) rfl).trans (record_word ag ((hm.laid.2 2 (Nat.le_of_lt (full 2 (by decide)).1)).1) 0x8 (by decide))))
  let u1567 := set u1566 3 (s.readU64 (entry s 2+16))
  have p12 : Run 12 _ ⟨u1567,1568,[f],recordImage s e ws1565⟩ := p11.snoc (step_load _ _ _ _ _ 3 8 0x10 (entry s 2+16) (s.readU64 (entry s 2+16)) lean_farms_1567 (congrArg (· + 0x10) w.user) ((read_record hm full (.acct 2 16) ws1565 (v := e.readU64 (entry s 2+16)) rfl).trans (record_word ag ((hm.laid.2 2 (Nat.le_of_lt (full 2 (by decide)).1)).1) 0x10 (by decide))))
  let u1568 := set u1567 4 (s.readU64 (entry s 2+24))
  have p13 : Run 13 _ ⟨u1568,1569,[f],recordImage s e ws1565⟩ := p12.snoc (step_load _ _ _ _ _ 4 8 0x18 (entry s 2+24) (s.readU64 (entry s 2+24)) lean_farms_1568 (congrArg (· + 0x18) w.user) ((read_record hm full (.acct 2 24) ws1565 (v := e.readU64 (entry s 2+24)) rfl).trans (record_word ag ((hm.laid.2 2 (Nat.le_of_lt (full 2 (by decide)).1)).1) 0x18 (by decide))))
  let u1569 := set u1568 0 (s.readU64 (entry s 2+32))
  have p14 : Run 14 _ ⟨u1569,1570,[f],recordImage s e ws1565⟩ := p13.snoc (step_load _ _ _ _ _ 0 8 0x20 (entry s 2+32) (s.readU64 (entry s 2+32)) lean_farms_1569 (congrArg (· + 0x20) w.user) ((read_record hm full (.acct 2 32) ws1565 (v := e.readU64 (entry s 2+32)) rfl).trans (record_word ag ((hm.laid.2 2 (Nat.le_of_lt (full 2 (by decide)).1)).1) 0x20 (by decide))))
  let ws1570 : List RecordWrite := ((.frame 0x200001f08),s.readU64 (entry s 2+32)) :: ws1565
  have p15 : Run 15 _ ⟨u1569,1571,[f],recordImage s e ws1570⟩ := p14.snoc (step_store _ _ _ _ _ 10 (.reg 0) 0xffffffffffffff08 (0x200001f08) (s.readU64 (entry s 2+32)) lean_farms_1570 (address_add _ _ _ w.stack rfl) (rfl))
  let ws1571 : List RecordWrite := ((.acct 1 128),s.readU64 (entry s 2+8)) :: ws1570
  have p16 : Run 16 _ ⟨u1569,1572,[f],recordImage s e ws1571⟩ := p15.snoc (step_store _ _ _ _ _ 7 (.reg 1) 0x80 (entry s 1+128) (s.readU64 (entry s 2+8)) lean_farms_1571 (congrArg (· + 0x80) w.position) (rfl))
  let ws1572 : List RecordWrite := ((.acct 1 136),s.readU64 (entry s 2+16)) :: ws1571
  have p17 : Run 17 _ ⟨u1569,1573,[f],recordImage s e ws1572⟩ := p16.snoc (step_store _ _ _ _ _ 7 (.reg 3) 0x88 (entry s 1+136) (s.readU64 (entry s 2+16)) lean_farms_1572 (congrArg (· + 0x88) w.position) (rfl))
  let ws1573 : List RecordWrite := ((.acct 1 144),s.readU64 (entry s 2+24)) :: ws1572
  have p18 : Run 18 _ ⟨u1569,1574,[f],recordImage s e ws1573⟩ := p17.snoc (step_store _ _ _ _ _ 7 (.reg 4) 0x90 (entry s 1+144) (s.readU64 (entry s 2+24)) lean_farms_1573 (congrArg (· + 0x90) w.position) (rfl))
  let u1574 := set u1569 5 (s.readU64 (entry s 2+32))
  have p19 : Run 19 _ ⟨u1574,1575,[f],recordImage s e ws1573⟩ := p18.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff08 (0x200001f08) (s.readU64 (entry s 2+32)) lean_farms_1574 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f08) ws1573 (v := s.readU64 (entry s 2+32)) rfl)))
  let ws1575 : List RecordWrite := ((.acct 1 152),s.readU64 (entry s 2+32)) :: ws1573
  have p20 : Run 20 _ ⟨u1574,1576,[f],recordImage s e ws1575⟩ := p19.snoc (step_store _ _ _ _ _ 7 (.reg 5) 0x98 (entry s 1+152) (s.readU64 (entry s 2+32)) lean_farms_1575 (congrArg (· + 0x98) w.position) (rfl))
  let ws1576 : List RecordWrite := ((.acct 1 160),amt) :: ws1575
  have p21 : Run 21 _ ⟨u1574,1577,[f],recordImage s e ws1576⟩ := p20.snoc (step_store _ _ _ _ _ 7 (.reg 2) 0xa0 (entry s 1+160) (amt) lean_farms_1576 (congrArg (· + 0xa0) w.position) (a2))
  let u1577 := set u1574 5 (lo)
  have p22 : Run 22 _ ⟨u1577,1578,[f],recordImage s e ws1576⟩ := p21.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff48 (0x200001f48) (lo) lean_farms_1577 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f48) ws1576 (v := e.readU64 (0x200001f48)) rfl).trans (low)))
  let ws1578 : List RecordWrite := ((.acct 1 168),lo) :: ws1576
  have p23 : Run 23 _ ⟨u1577,1579,[f],recordImage s e ws1578⟩ := p22.snoc (step_store _ _ _ _ _ 7 (.reg 5) 0xa8 (entry s 1+168) (lo) lean_farms_1578 (congrArg (· + 0xa8) w.position) (rfl))
  let u1579 := set u1577 5 (hi)
  have p24 : Run 24 _ ⟨u1579,1580,[f],recordImage s e ws1578⟩ := p23.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff40 (0x200001f40) (hi) lean_farms_1579 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f40) ws1578 (v := e.readU64 (0x200001f40)) rfl).trans (high)))
  let ws1580 : List RecordWrite := ((.acct 1 176),hi) :: ws1578
  have p25 : Run 25 _ ⟨u1579,1581,[f],recordImage s e ws1580⟩ := p24.snoc (step_store _ _ _ _ _ 7 (.reg 5) 0xb0 (entry s 1+176) (hi) lean_farms_1580 (congrArg (· + 0xb0) w.position) (rfl))
  let u1581 := set u1579 5 (due)
  have p26 : Run 26 _ ⟨u1581,1582,[f],recordImage s e ws1580⟩ := p25.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff38 (0x200001f38) (due) lean_farms_1581 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f38) ws1580 (v := e.readU64 (0x200001f38)) rfl).trans (paid)))
  let ws1582 : List RecordWrite := ((.acct 1 184),due) :: ws1580
  have p27 : Run 27 _ ⟨u1581,1583,[f],recordImage s e ws1582⟩ := p26.snoc (step_store _ _ _ _ _ 7 (.reg 5) 0xb8 (entry s 1+184) (due) lean_farms_1582 (congrArg (· + 0xb8) w.position) (rfl))
  let u1583 := set u1581 2 (0x200002000)
  have p28 : Run 28 _ ⟨u1583,1584,[f],recordImage s e ws1582⟩ := p27.snoc (step_mov _ _ _ _ 2 (.reg 10) (0x200002000) lean_farms_1583 (w.stack))
  let u1584 := set u1583 2 (0x200001fb0)
  have p29 : Run 29 _ ⟨u1584,1585,[f],recordImage s e ws1582⟩ := p28.snoc (addImm 1584 2 0xffffffffffffffb0 0x200001fb0 u1583 [f] (recordImage s e ws1582) lean_farms_1584 (address_add 0x200002000 0xffffffffffffffb0 0x200001fb0 (show u1583 2 = 0x200002000 from rfl) (by decide)))
  let u1585 := set u1584 0 (entry s 3)
  have p30 : Run 30 _ ⟨u1585,1586,[f],recordImage s e ws1582⟩ := p29.snoc (step_load _ _ _ _ _ 0 10 0xffffffffffffff68 (0x200001f68) (entry s 3) lean_farms_1585 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f68) ws1582 (v := e.readU64 (0x200001f68)) rfl).trans (cd.source)))
  let ws1586 : List RecordWrite := ((.frame 0x200001fb0),entry s 3) :: ws1582
  have p31 : Run 31 _ ⟨u1585,1587,[f],recordImage s e ws1586⟩ := p30.snoc (step_store _ _ _ _ _ 10 (.reg 0) 0xffffffffffffffb0 (0x200001fb0) (entry s 3) lean_farms_1586 (address_add _ _ _ w.stack rfl) (rfl))
  let u1587 := set u1585 0 (entry s 5)
  have p32 : Run 32 _ ⟨u1587,1588,[f],recordImage s e ws1586⟩ := p31.snoc (step_load _ _ _ _ _ 0 10 0xffffffffffffff80 (0x200001f80) (entry s 5) lean_farms_1587 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f80) ws1586 (v := e.readU64 (0x200001f80)) rfl).trans (cd.mint)))
  let ws1588 : List RecordWrite := ((.frame 0x200001fb8),entry s 5) :: ws1586
  have p33 : Run 33 _ ⟨u1587,1589,[f],recordImage s e ws1588⟩ := p32.snoc (step_store _ _ _ _ _ 10 (.reg 0) 0xffffffffffffffb8 (0x200001fb8) (entry s 5) lean_farms_1588 (address_add _ _ _ w.stack rfl) (rfl))
  let u1589 := set u1587 0 (entry s 4)
  have p34 : Run 34 _ ⟨u1589,1590,[f],recordImage s e ws1588⟩ := p33.snoc (step_load _ _ _ _ _ 0 10 0xffffffffffffff88 (0x200001f88) (entry s 4) lean_farms_1589 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f88) ws1588 (v := e.readU64 (0x200001f88)) rfl).trans (cd.vault)))
  let ws1590 : List RecordWrite := ((.frame 0x200001fc0),entry s 4) :: ws1588
  have p35 : Run 35 _ ⟨u1589,1591,[f],recordImage s e ws1590⟩ := p34.snoc (step_store _ _ _ _ _ 10 (.reg 0) 0xffffffffffffffc0 (0x200001fc0) (entry s 4) lean_farms_1590 (address_add _ _ _ w.stack rfl) (rfl))
  let ws1591 : List RecordWrite := ((.frame 0x200001fc8),entry s 2) :: ws1590
  have p36 : Run 36 _ ⟨u1589,1592,[f],recordImage s e ws1591⟩ := p35.snoc (step_store _ _ _ _ _ 10 (.reg 8) 0xffffffffffffffc8 (0x200001fc8) (entry s 2) lean_farms_1591 (address_add _ _ _ w.stack rfl) (w.user))
  let u1592 := set u1589 1 (entry s 7)
  have p37 : Run 37 _ ⟨u1592,1593,[f],recordImage s e ws1591⟩ := p36.snoc (step_load _ _ _ _ _ 1 10 0xffffffffffffff78 (0x200001f78) (entry s 7) lean_farms_1592 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f78) ws1591 (v := e.readU64 (0x200001f78)) rfl).trans (cd.token)))
  let u1593 := set u1592 3 (deposit s)
  have p38 : Run 38 _ ⟨u1593,1594,[f],recordImage s e ws1591⟩ := p37.snoc (step_mov _ _ _ _ 3 (.reg 9) (deposit s) lean_farms_1593 (w.amount))
  let u1594 := set u1593 4 (stakeDecimals s)
  have p39 : Run 39 _ ⟨u1594,1595,[f],recordImage s e ws1591⟩ := p38.snoc (step_load _ _ _ _ _ 4 10 0xffffffffffffff58 (0x200001f58) (stakeDecimals s) lean_farms_1594 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f58) ws1591 (v := e.readU64 (0x200001f58)) rfl).trans (cd.decimals)))
  let u1595 := set u1594 5 (0x0)
  have p40 : Run 40 _ ⟨u1595,1596,[f],recordImage s e ws1591⟩ := p39.snoc (step_mov _ _ _ _ 5 (.imm 0x0) (0x0) lean_farms_1595 (rfl))
  exact ⟨u1595,rfl,rfl,rfl,rfl,rfl,w.user,w.amount,w.stack,finish_tail p40 tail⟩
end FarmAudit.Guard.Staking
