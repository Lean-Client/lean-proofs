import FarmAudit.StakeTransferLayout
set_option maxRecDepth 12000
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser
theorem vector_stale (hm : Machine s pid) (full : ∀ i < 8, Full s i) (ag : InputAgrees s e) (cd : CallerData s e)
    (r : Nat → UInt64) (w : WindowRegs s r) (a2 : r 2 = amt)
    (low : e.readU64 Route.stale.lowAddr = lo) (high : e.readU64 Route.stale.highAddr = hi)
    (paid : e.readU64 Route.stale.dueAddr = due)
    (tail : Finishes ⟨r,1636,[f],(farmRecord s e last lo hi total).writeU64 (entry s 1+88) 0x313030534f50464c⟩ after) :
    Ready Route.stale s e after f last lo hi total amt due := by
  let ws0 := headerWords last lo hi total
  let p0 := Run.zero (Mach.mk r 1636 [f] (recordImage s e ws0))
  let u1636 := set r 3 (s.readU64 (entry s 0+8))
  have p1 : Run 1 _ ⟨u1636,1637,[f],recordImage s e ws0⟩ := p0.snoc (step_load _ _ _ _ _ 3 6 0x8 (entry s 0+8) (s.readU64 (entry s 0+8)) lean_farms_1636 (congrArg (· + 0x8) w.farm) ((read_record hm full (.acct 0 8) ws0 (v := e.readU64 (entry s 0+8)) rfl).trans (record_word ag ((hm.laid.2 0 (Nat.le_of_lt (full 0 (by decide)).1)).1) 0x8 (by decide))))
  let u1637 := set u1636 4 (s.readU64 (entry s 0+16))
  have p2 : Run 2 _ ⟨u1637,1638,[f],recordImage s e ws0⟩ := p1.snoc (step_load _ _ _ _ _ 4 6 0x10 (entry s 0+16) (s.readU64 (entry s 0+16)) lean_farms_1637 (congrArg (· + 0x10) w.farm) ((read_record hm full (.acct 0 16) ws0 (v := e.readU64 (entry s 0+16)) rfl).trans (record_word ag ((hm.laid.2 0 (Nat.le_of_lt (full 0 (by decide)).1)).1) 0x10 (by decide))))
  let u1638 := set u1637 1 (s.readU64 (entry s 0+24))
  have p3 : Run 3 _ ⟨u1638,1639,[f],recordImage s e ws0⟩ := p2.snoc (step_load _ _ _ _ _ 1 6 0x18 (entry s 0+24) (s.readU64 (entry s 0+24)) lean_farms_1638 (congrArg (· + 0x18) w.farm) ((read_record hm full (.acct 0 24) ws0 (v := e.readU64 (entry s 0+24)) rfl).trans (record_word ag ((hm.laid.2 0 (Nat.le_of_lt (full 0 (by decide)).1)).1) 0x18 (by decide))))
  let u1639 := set u1638 6 (s.readU64 (entry s 0+32))
  have p4 : Run 4 _ ⟨u1639,1640,[f],recordImage s e ws0⟩ := p3.snoc (step_load _ _ _ _ _ 6 6 0x20 (entry s 0+32) (s.readU64 (entry s 0+32)) lean_farms_1639 (congrArg (· + 0x20) w.farm) ((read_record hm full (.acct 0 32) ws0 (v := e.readU64 (entry s 0+32)) rfl).trans (record_word ag ((hm.laid.2 0 (Nat.le_of_lt (full 0 (by decide)).1)).1) 0x20 (by decide))))
  let ws1640 : List RecordWrite := ((.acct 1 96),s.readU64 (entry s 0+8)) :: ws0
  have p5 : Run 5 _ ⟨u1639,1641,[f],recordImage s e ws1640⟩ := p4.snoc (step_store _ _ _ _ _ 7 (.reg 3) 0x60 (entry s 1+96) (s.readU64 (entry s 0+8)) lean_farms_1640 (congrArg (· + 0x60) w.position) (rfl))
  let ws1641 : List RecordWrite := ((.acct 1 104),s.readU64 (entry s 0+16)) :: ws1640
  have p6 : Run 6 _ ⟨u1639,1642,[f],recordImage s e ws1641⟩ := p5.snoc (step_store _ _ _ _ _ 7 (.reg 4) 0x68 (entry s 1+104) (s.readU64 (entry s 0+16)) lean_farms_1641 (congrArg (· + 0x68) w.position) (rfl))
  let ws1642 : List RecordWrite := ((.acct 1 112),s.readU64 (entry s 0+24)) :: ws1641
  have p7 : Run 7 _ ⟨u1639,1643,[f],recordImage s e ws1642⟩ := p6.snoc (step_store _ _ _ _ _ 7 (.reg 1) 0x70 (entry s 1+112) (s.readU64 (entry s 0+24)) lean_farms_1642 (congrArg (· + 0x70) w.position) (rfl))
  let ws1643 : List RecordWrite := ((.acct 1 120),s.readU64 (entry s 0+32)) :: ws1642
  have p8 : Run 8 _ ⟨u1639,1644,[f],recordImage s e ws1643⟩ := p7.snoc (step_store _ _ _ _ _ 7 (.reg 6) 0x78 (entry s 1+120) (s.readU64 (entry s 0+32)) lean_farms_1643 (congrArg (· + 0x78) w.position) (rfl))
  let u1644 := set u1639 1 (s.readU64 (entry s 2+8))
  have p9 : Run 9 _ ⟨u1644,1645,[f],recordImage s e ws1643⟩ := p8.snoc (step_load _ _ _ _ _ 1 8 0x8 (entry s 2+8) (s.readU64 (entry s 2+8)) lean_farms_1644 (congrArg (· + 0x8) w.user) ((read_record hm full (.acct 2 8) ws1643 (v := e.readU64 (entry s 2+8)) rfl).trans (record_word ag ((hm.laid.2 2 (Nat.le_of_lt (full 2 (by decide)).1)).1) 0x8 (by decide))))
  let u1645 := set u1644 3 (s.readU64 (entry s 2+16))
  have p10 : Run 10 _ ⟨u1645,1646,[f],recordImage s e ws1643⟩ := p9.snoc (step_load _ _ _ _ _ 3 8 0x10 (entry s 2+16) (s.readU64 (entry s 2+16)) lean_farms_1645 (congrArg (· + 0x10) w.user) ((read_record hm full (.acct 2 16) ws1643 (v := e.readU64 (entry s 2+16)) rfl).trans (record_word ag ((hm.laid.2 2 (Nat.le_of_lt (full 2 (by decide)).1)).1) 0x10 (by decide))))
  let u1646 := set u1645 4 (s.readU64 (entry s 2+24))
  have p11 : Run 11 _ ⟨u1646,1647,[f],recordImage s e ws1643⟩ := p10.snoc (step_load _ _ _ _ _ 4 8 0x18 (entry s 2+24) (s.readU64 (entry s 2+24)) lean_farms_1646 (congrArg (· + 0x18) w.user) ((read_record hm full (.acct 2 24) ws1643 (v := e.readU64 (entry s 2+24)) rfl).trans (record_word ag ((hm.laid.2 2 (Nat.le_of_lt (full 2 (by decide)).1)).1) 0x18 (by decide))))
  let u1647 := set u1646 6 (s.readU64 (entry s 2+32))
  have p12 : Run 12 _ ⟨u1647,1648,[f],recordImage s e ws1643⟩ := p11.snoc (step_load _ _ _ _ _ 6 8 0x20 (entry s 2+32) (s.readU64 (entry s 2+32)) lean_farms_1647 (congrArg (· + 0x20) w.user) ((read_record hm full (.acct 2 32) ws1643 (v := e.readU64 (entry s 2+32)) rfl).trans (record_word ag ((hm.laid.2 2 (Nat.le_of_lt (full 2 (by decide)).1)).1) 0x20 (by decide))))
  let ws1648 : List RecordWrite := ((.acct 1 128),s.readU64 (entry s 2+8)) :: ws1643
  have p13 : Run 13 _ ⟨u1647,1649,[f],recordImage s e ws1648⟩ := p12.snoc (step_store _ _ _ _ _ 7 (.reg 1) 0x80 (entry s 1+128) (s.readU64 (entry s 2+8)) lean_farms_1648 (congrArg (· + 0x80) w.position) (rfl))
  let ws1649 : List RecordWrite := ((.acct 1 136),s.readU64 (entry s 2+16)) :: ws1648
  have p14 : Run 14 _ ⟨u1647,1650,[f],recordImage s e ws1649⟩ := p13.snoc (step_store _ _ _ _ _ 7 (.reg 3) 0x88 (entry s 1+136) (s.readU64 (entry s 2+16)) lean_farms_1649 (congrArg (· + 0x88) w.position) (rfl))
  let ws1650 : List RecordWrite := ((.acct 1 144),s.readU64 (entry s 2+24)) :: ws1649
  have p15 : Run 15 _ ⟨u1647,1651,[f],recordImage s e ws1650⟩ := p14.snoc (step_store _ _ _ _ _ 7 (.reg 4) 0x90 (entry s 1+144) (s.readU64 (entry s 2+24)) lean_farms_1650 (congrArg (· + 0x90) w.position) (rfl))
  let ws1651 : List RecordWrite := ((.acct 1 152),s.readU64 (entry s 2+32)) :: ws1650
  have p16 : Run 16 _ ⟨u1647,1652,[f],recordImage s e ws1651⟩ := p15.snoc (step_store _ _ _ _ _ 7 (.reg 6) 0x98 (entry s 1+152) (s.readU64 (entry s 2+32)) lean_farms_1651 (congrArg (· + 0x98) w.position) (rfl))
  let ws1652 : List RecordWrite := ((.acct 1 160),amt) :: ws1651
  have p17 : Run 17 _ ⟨u1647,1653,[f],recordImage s e ws1652⟩ := p16.snoc (step_store _ _ _ _ _ 7 (.reg 2) 0xa0 (entry s 1+160) (amt) lean_farms_1652 (congrArg (· + 0xa0) w.position) (a2))
  let u1653 := set u1647 5 (lo)
  have p18 : Run 18 _ ⟨u1653,1654,[f],recordImage s e ws1652⟩ := p17.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff48 (0x200001f48) (lo) lean_farms_1653 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f48) ws1652 (v := e.readU64 (0x200001f48)) rfl).trans (low)))
  let ws1654 : List RecordWrite := ((.acct 1 168),lo) :: ws1652
  have p19 : Run 19 _ ⟨u1653,1655,[f],recordImage s e ws1654⟩ := p18.snoc (step_store _ _ _ _ _ 7 (.reg 5) 0xa8 (entry s 1+168) (lo) lean_farms_1654 (congrArg (· + 0xa8) w.position) (rfl))
  let u1655 := set u1653 5 (hi)
  have p20 : Run 20 _ ⟨u1655,1656,[f],recordImage s e ws1654⟩ := p19.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff40 (0x200001f40) (hi) lean_farms_1655 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f40) ws1654 (v := e.readU64 (0x200001f40)) rfl).trans (high)))
  let ws1656 : List RecordWrite := ((.acct 1 176),hi) :: ws1654
  have p21 : Run 21 _ ⟨u1655,1657,[f],recordImage s e ws1656⟩ := p20.snoc (step_store _ _ _ _ _ 7 (.reg 5) 0xb0 (entry s 1+176) (hi) lean_farms_1656 (congrArg (· + 0xb0) w.position) (rfl))
  let u1657 := set u1655 5 (due)
  have p22 : Run 22 _ ⟨u1657,1658,[f],recordImage s e ws1656⟩ := p21.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff28 (0x200001f28) (due) lean_farms_1657 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f28) ws1656 (v := e.readU64 (0x200001f28)) rfl).trans (paid)))
  let ws1658 : List RecordWrite := ((.acct 1 184),due) :: ws1656
  have p23 : Run 23 _ ⟨u1657,1659,[f],recordImage s e ws1658⟩ := p22.snoc (step_store _ _ _ _ _ 7 (.reg 5) 0xb8 (entry s 1+184) (due) lean_farms_1658 (congrArg (· + 0xb8) w.position) (rfl))
  let u1659 := set u1657 2 (0x200002000)
  have p24 : Run 24 _ ⟨u1659,1660,[f],recordImage s e ws1658⟩ := p23.snoc (step_mov _ _ _ _ 2 (.reg 10) (0x200002000) lean_farms_1659 (w.stack))
  let u1660 := set u1659 2 (0x200001fb0)
  have p25 : Run 25 _ ⟨u1660,1661,[f],recordImage s e ws1658⟩ := p24.snoc (addImm 1660 2 0xffffffffffffffb0 0x200001fb0 u1659 [f] (recordImage s e ws1658) lean_farms_1660 (address_add 0x200002000 0xffffffffffffffb0 0x200001fb0 (show u1659 2 = 0x200002000 from rfl) (by decide)))
  let u1661 := set u1660 0 (entry s 3)
  have p26 : Run 26 _ ⟨u1661,1662,[f],recordImage s e ws1658⟩ := p25.snoc (step_load _ _ _ _ _ 0 10 0xffffffffffffff68 (0x200001f68) (entry s 3) lean_farms_1661 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f68) ws1658 (v := e.readU64 (0x200001f68)) rfl).trans (cd.source)))
  let ws1662 : List RecordWrite := ((.frame 0x200001fb0),entry s 3) :: ws1658
  have p27 : Run 27 _ ⟨u1661,1663,[f],recordImage s e ws1662⟩ := p26.snoc (step_store _ _ _ _ _ 10 (.reg 0) 0xffffffffffffffb0 (0x200001fb0) (entry s 3) lean_farms_1662 (address_add _ _ _ w.stack rfl) (rfl))
  let u1663 := set u1661 0 (entry s 5)
  have p28 : Run 28 _ ⟨u1663,1664,[f],recordImage s e ws1662⟩ := p27.snoc (step_load _ _ _ _ _ 0 10 0xffffffffffffff80 (0x200001f80) (entry s 5) lean_farms_1663 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f80) ws1662 (v := e.readU64 (0x200001f80)) rfl).trans (cd.mint)))
  let ws1664 : List RecordWrite := ((.frame 0x200001fb8),entry s 5) :: ws1662
  have p29 : Run 29 _ ⟨u1663,1665,[f],recordImage s e ws1664⟩ := p28.snoc (step_store _ _ _ _ _ 10 (.reg 0) 0xffffffffffffffb8 (0x200001fb8) (entry s 5) lean_farms_1664 (address_add _ _ _ w.stack rfl) (rfl))
  let u1665 := set u1663 0 (entry s 4)
  have p30 : Run 30 _ ⟨u1665,1666,[f],recordImage s e ws1664⟩ := p29.snoc (step_load _ _ _ _ _ 0 10 0xffffffffffffff88 (0x200001f88) (entry s 4) lean_farms_1665 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f88) ws1664 (v := e.readU64 (0x200001f88)) rfl).trans (cd.vault)))
  let ws1666 : List RecordWrite := ((.frame 0x200001fc0),entry s 4) :: ws1664
  have p31 : Run 31 _ ⟨u1665,1667,[f],recordImage s e ws1666⟩ := p30.snoc (step_store _ _ _ _ _ 10 (.reg 0) 0xffffffffffffffc0 (0x200001fc0) (entry s 4) lean_farms_1666 (address_add _ _ _ w.stack rfl) (rfl))
  let ws1667 : List RecordWrite := ((.frame 0x200001fc8),entry s 2) :: ws1666
  have p32 : Run 32 _ ⟨u1665,1668,[f],recordImage s e ws1667⟩ := p31.snoc (step_store _ _ _ _ _ 10 (.reg 8) 0xffffffffffffffc8 (0x200001fc8) (entry s 2) lean_farms_1667 (address_add _ _ _ w.stack rfl) (w.user))
  let u1668 := set u1665 1 (entry s 7)
  have p33 : Run 33 _ ⟨u1668,1669,[f],recordImage s e ws1667⟩ := p32.snoc (step_load _ _ _ _ _ 1 10 0xffffffffffffff78 (0x200001f78) (entry s 7) lean_farms_1668 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f78) ws1667 (v := e.readU64 (0x200001f78)) rfl).trans (cd.token)))
  let u1669 := set u1668 3 (deposit s)
  have p34 : Run 34 _ ⟨u1669,1670,[f],recordImage s e ws1667⟩ := p33.snoc (step_mov _ _ _ _ 3 (.reg 9) (deposit s) lean_farms_1669 (w.amount))
  let u1670 := set u1669 4 (stakeDecimals s)
  have p35 : Run 35 _ ⟨u1670,1671,[f],recordImage s e ws1667⟩ := p34.snoc (step_load _ _ _ _ _ 4 10 0xffffffffffffff58 (0x200001f58) (stakeDecimals s) lean_farms_1670 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f58) ws1667 (v := e.readU64 (0x200001f58)) rfl).trans (cd.decimals)))
  let u1671 := set u1670 5 (0x0)
  have p36 : Run 36 _ ⟨u1671,1672,[f],recordImage s e ws1667⟩ := p35.snoc (step_mov _ _ _ _ 5 (.imm 0x0) (0x0) lean_farms_1671 (rfl))
  exact ⟨u1671,rfl,rfl,rfl,rfl,rfl,w.user,w.amount,w.stack,finish_tail p36 tail⟩
end FarmAudit.Guard.Staking
