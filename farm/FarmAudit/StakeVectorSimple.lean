import FarmAudit.StakeTransferLayout
set_option maxRecDepth 12000
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser
theorem vector_simple (hm : Machine s pid) (full : ∀ i < 8, Full s i) (ag : InputAgrees s e) (cd : CallerData s e)
    (r : Nat → UInt64) (w : WindowRegs s r) (a2 : r 2 = amt)
    (low : e.readU64 Route.simple.lowAddr = lo) (high : e.readU64 Route.simple.highAddr = hi)
    (paid : e.readU64 Route.simple.dueAddr = due)
    (tail : Finishes ⟨r,1386,[f],(farmRecord s e last lo hi total).writeU64 (entry s 1+88) 0x313030534f50464c⟩ after) :
    Ready Route.simple s e after f last lo hi total amt due := by
  let ws0 := headerWords last lo hi total
  let p0 := Run.zero (Mach.mk r 1386 [f] (recordImage s e ws0))
  let u1386 := set r 3 (s.readU64 (entry s 0+8))
  have p1 : Run 1 _ ⟨u1386,1387,[f],recordImage s e ws0⟩ := p0.snoc (step_load _ _ _ _ _ 3 6 0x8 (entry s 0+8) (s.readU64 (entry s 0+8)) lean_farms_1386 (congrArg (· + 0x8) w.farm) ((read_record hm full (.acct 0 8) ws0 (v := e.readU64 (entry s 0+8)) rfl).trans (record_word ag ((hm.laid.2 0 (Nat.le_of_lt (full 0 (by decide)).1)).1) 0x8 (by decide))))
  let u1387 := set u1386 4 (s.readU64 (entry s 0+16))
  have p2 : Run 2 _ ⟨u1387,1388,[f],recordImage s e ws0⟩ := p1.snoc (step_load _ _ _ _ _ 4 6 0x10 (entry s 0+16) (s.readU64 (entry s 0+16)) lean_farms_1387 (congrArg (· + 0x10) w.farm) ((read_record hm full (.acct 0 16) ws0 (v := e.readU64 (entry s 0+16)) rfl).trans (record_word ag ((hm.laid.2 0 (Nat.le_of_lt (full 0 (by decide)).1)).1) 0x10 (by decide))))
  let u1388 := set u1387 1 (s.readU64 (entry s 0+24))
  have p3 : Run 3 _ ⟨u1388,1389,[f],recordImage s e ws0⟩ := p2.snoc (step_load _ _ _ _ _ 1 6 0x18 (entry s 0+24) (s.readU64 (entry s 0+24)) lean_farms_1388 (congrArg (· + 0x18) w.farm) ((read_record hm full (.acct 0 24) ws0 (v := e.readU64 (entry s 0+24)) rfl).trans (record_word ag ((hm.laid.2 0 (Nat.le_of_lt (full 0 (by decide)).1)).1) 0x18 (by decide))))
  let u1389 := set u1388 0 (s.readU64 (entry s 0+32))
  have p4 : Run 4 _ ⟨u1389,1390,[f],recordImage s e ws0⟩ := p3.snoc (step_load _ _ _ _ _ 0 6 0x20 (entry s 0+32) (s.readU64 (entry s 0+32)) lean_farms_1389 (congrArg (· + 0x20) w.farm) ((read_record hm full (.acct 0 32) ws0 (v := e.readU64 (entry s 0+32)) rfl).trans (record_word ag ((hm.laid.2 0 (Nat.le_of_lt (full 0 (by decide)).1)).1) 0x20 (by decide))))
  let ws1390 : List RecordWrite := ((.frame 0x200001f10),s.readU64 (entry s 0+32)) :: ws0
  have p5 : Run 5 _ ⟨u1389,1391,[f],recordImage s e ws1390⟩ := p4.snoc (step_store _ _ _ _ _ 10 (.reg 0) 0xffffffffffffff10 (0x200001f10) (s.readU64 (entry s 0+32)) lean_farms_1390 (address_add _ _ _ w.stack rfl) (rfl))
  let ws1391 : List RecordWrite := ((.acct 1 96),s.readU64 (entry s 0+8)) :: ws1390
  have p6 : Run 6 _ ⟨u1389,1392,[f],recordImage s e ws1391⟩ := p5.snoc (step_store _ _ _ _ _ 7 (.reg 3) 0x60 (entry s 1+96) (s.readU64 (entry s 0+8)) lean_farms_1391 (congrArg (· + 0x60) w.position) (rfl))
  let ws1392 : List RecordWrite := ((.acct 1 104),s.readU64 (entry s 0+16)) :: ws1391
  have p7 : Run 7 _ ⟨u1389,1393,[f],recordImage s e ws1392⟩ := p6.snoc (step_store _ _ _ _ _ 7 (.reg 4) 0x68 (entry s 1+104) (s.readU64 (entry s 0+16)) lean_farms_1392 (congrArg (· + 0x68) w.position) (rfl))
  let ws1393 : List RecordWrite := ((.acct 1 112),s.readU64 (entry s 0+24)) :: ws1392
  have p8 : Run 8 _ ⟨u1389,1394,[f],recordImage s e ws1393⟩ := p7.snoc (step_store _ _ _ _ _ 7 (.reg 1) 0x70 (entry s 1+112) (s.readU64 (entry s 0+24)) lean_farms_1393 (congrArg (· + 0x70) w.position) (rfl))
  let u1394 := set u1389 5 (s.readU64 (entry s 0+32))
  have p9 : Run 9 _ ⟨u1394,1395,[f],recordImage s e ws1393⟩ := p8.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff10 (0x200001f10) (s.readU64 (entry s 0+32)) lean_farms_1394 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f10) ws1393 (v := s.readU64 (entry s 0+32)) rfl)))
  let ws1395 : List RecordWrite := ((.acct 1 120),s.readU64 (entry s 0+32)) :: ws1393
  have p10 : Run 10 _ ⟨u1394,1396,[f],recordImage s e ws1395⟩ := p9.snoc (step_store _ _ _ _ _ 7 (.reg 5) 0x78 (entry s 1+120) (s.readU64 (entry s 0+32)) lean_farms_1395 (congrArg (· + 0x78) w.position) (rfl))
  let u1396 := set u1394 1 (s.readU64 (entry s 2+8))
  have p11 : Run 11 _ ⟨u1396,1397,[f],recordImage s e ws1395⟩ := p10.snoc (step_load _ _ _ _ _ 1 8 0x8 (entry s 2+8) (s.readU64 (entry s 2+8)) lean_farms_1396 (congrArg (· + 0x8) w.user) ((read_record hm full (.acct 2 8) ws1395 (v := e.readU64 (entry s 2+8)) rfl).trans (record_word ag ((hm.laid.2 2 (Nat.le_of_lt (full 2 (by decide)).1)).1) 0x8 (by decide))))
  let u1397 := set u1396 3 (s.readU64 (entry s 2+16))
  have p12 : Run 12 _ ⟨u1397,1398,[f],recordImage s e ws1395⟩ := p11.snoc (step_load _ _ _ _ _ 3 8 0x10 (entry s 2+16) (s.readU64 (entry s 2+16)) lean_farms_1397 (congrArg (· + 0x10) w.user) ((read_record hm full (.acct 2 16) ws1395 (v := e.readU64 (entry s 2+16)) rfl).trans (record_word ag ((hm.laid.2 2 (Nat.le_of_lt (full 2 (by decide)).1)).1) 0x10 (by decide))))
  let u1398 := set u1397 4 (s.readU64 (entry s 2+24))
  have p13 : Run 13 _ ⟨u1398,1399,[f],recordImage s e ws1395⟩ := p12.snoc (step_load _ _ _ _ _ 4 8 0x18 (entry s 2+24) (s.readU64 (entry s 2+24)) lean_farms_1398 (congrArg (· + 0x18) w.user) ((read_record hm full (.acct 2 24) ws1395 (v := e.readU64 (entry s 2+24)) rfl).trans (record_word ag ((hm.laid.2 2 (Nat.le_of_lt (full 2 (by decide)).1)).1) 0x18 (by decide))))
  let u1399 := set u1398 0 (s.readU64 (entry s 2+32))
  have p14 : Run 14 _ ⟨u1399,1400,[f],recordImage s e ws1395⟩ := p13.snoc (step_load _ _ _ _ _ 0 8 0x20 (entry s 2+32) (s.readU64 (entry s 2+32)) lean_farms_1399 (congrArg (· + 0x20) w.user) ((read_record hm full (.acct 2 32) ws1395 (v := e.readU64 (entry s 2+32)) rfl).trans (record_word ag ((hm.laid.2 2 (Nat.le_of_lt (full 2 (by decide)).1)).1) 0x20 (by decide))))
  let ws1400 : List RecordWrite := ((.frame 0x200001f10),s.readU64 (entry s 2+32)) :: ws1395
  have p15 : Run 15 _ ⟨u1399,1401,[f],recordImage s e ws1400⟩ := p14.snoc (step_store _ _ _ _ _ 10 (.reg 0) 0xffffffffffffff10 (0x200001f10) (s.readU64 (entry s 2+32)) lean_farms_1400 (address_add _ _ _ w.stack rfl) (rfl))
  let ws1401 : List RecordWrite := ((.acct 1 128),s.readU64 (entry s 2+8)) :: ws1400
  have p16 : Run 16 _ ⟨u1399,1402,[f],recordImage s e ws1401⟩ := p15.snoc (step_store _ _ _ _ _ 7 (.reg 1) 0x80 (entry s 1+128) (s.readU64 (entry s 2+8)) lean_farms_1401 (congrArg (· + 0x80) w.position) (rfl))
  let ws1402 : List RecordWrite := ((.acct 1 136),s.readU64 (entry s 2+16)) :: ws1401
  have p17 : Run 17 _ ⟨u1399,1403,[f],recordImage s e ws1402⟩ := p16.snoc (step_store _ _ _ _ _ 7 (.reg 3) 0x88 (entry s 1+136) (s.readU64 (entry s 2+16)) lean_farms_1402 (congrArg (· + 0x88) w.position) (rfl))
  let ws1403 : List RecordWrite := ((.acct 1 144),s.readU64 (entry s 2+24)) :: ws1402
  have p18 : Run 18 _ ⟨u1399,1404,[f],recordImage s e ws1403⟩ := p17.snoc (step_store _ _ _ _ _ 7 (.reg 4) 0x90 (entry s 1+144) (s.readU64 (entry s 2+24)) lean_farms_1403 (congrArg (· + 0x90) w.position) (rfl))
  let u1404 := set u1399 5 (s.readU64 (entry s 2+32))
  have p19 : Run 19 _ ⟨u1404,1405,[f],recordImage s e ws1403⟩ := p18.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff10 (0x200001f10) (s.readU64 (entry s 2+32)) lean_farms_1404 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f10) ws1403 (v := s.readU64 (entry s 2+32)) rfl)))
  let ws1405 : List RecordWrite := ((.acct 1 152),s.readU64 (entry s 2+32)) :: ws1403
  have p20 : Run 20 _ ⟨u1404,1406,[f],recordImage s e ws1405⟩ := p19.snoc (step_store _ _ _ _ _ 7 (.reg 5) 0x98 (entry s 1+152) (s.readU64 (entry s 2+32)) lean_farms_1405 (congrArg (· + 0x98) w.position) (rfl))
  let ws1406 : List RecordWrite := ((.acct 1 160),amt) :: ws1405
  have p21 : Run 21 _ ⟨u1404,1407,[f],recordImage s e ws1406⟩ := p20.snoc (step_store _ _ _ _ _ 7 (.reg 2) 0xa0 (entry s 1+160) (amt) lean_farms_1406 (congrArg (· + 0xa0) w.position) (a2))
  let u1407 := set u1404 5 (lo)
  have p22 : Run 22 _ ⟨u1407,1408,[f],recordImage s e ws1406⟩ := p21.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff18 (0x200001f18) (lo) lean_farms_1407 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f18) ws1406 (v := e.readU64 (0x200001f18)) rfl).trans (low)))
  let ws1408 : List RecordWrite := ((.acct 1 168),lo) :: ws1406
  have p23 : Run 23 _ ⟨u1407,1409,[f],recordImage s e ws1408⟩ := p22.snoc (step_store _ _ _ _ _ 7 (.reg 5) 0xa8 (entry s 1+168) (lo) lean_farms_1408 (congrArg (· + 0xa8) w.position) (rfl))
  let u1409 := set u1407 5 (hi)
  have p24 : Run 24 _ ⟨u1409,1410,[f],recordImage s e ws1408⟩ := p23.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff38 (0x200001f38) (hi) lean_farms_1409 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f38) ws1408 (v := e.readU64 (0x200001f38)) rfl).trans (high)))
  let ws1410 : List RecordWrite := ((.acct 1 176),hi) :: ws1408
  have p25 : Run 25 _ ⟨u1409,1411,[f],recordImage s e ws1410⟩ := p24.snoc (step_store _ _ _ _ _ 7 (.reg 5) 0xb0 (entry s 1+176) (hi) lean_farms_1410 (congrArg (· + 0xb0) w.position) (rfl))
  let u1411 := set u1409 5 (due)
  have p26 : Run 26 _ ⟨u1411,1412,[f],recordImage s e ws1410⟩ := p25.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff08 (0x200001f08) (due) lean_farms_1411 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f08) ws1410 (v := e.readU64 (0x200001f08)) rfl).trans (paid)))
  let ws1412 : List RecordWrite := ((.acct 1 184),due) :: ws1410
  have p27 : Run 27 _ ⟨u1411,1413,[f],recordImage s e ws1412⟩ := p26.snoc (step_store _ _ _ _ _ 7 (.reg 5) 0xb8 (entry s 1+184) (due) lean_farms_1412 (congrArg (· + 0xb8) w.position) (rfl))
  let u1413 := set u1411 2 (0x200002000)
  have p28 : Run 28 _ ⟨u1413,1414,[f],recordImage s e ws1412⟩ := p27.snoc (step_mov _ _ _ _ 2 (.reg 10) (0x200002000) lean_farms_1413 (w.stack))
  let u1414 := set u1413 2 (0x200001f90)
  have p29 : Run 29 _ ⟨u1414,1415,[f],recordImage s e ws1412⟩ := p28.snoc (addImm 1414 2 0xffffffffffffff90 0x200001f90 u1413 [f] (recordImage s e ws1412) lean_farms_1414 (address_add 0x200002000 0xffffffffffffff90 0x200001f90 (show u1413 2 = 0x200002000 from rfl) (by decide)))
  let u1415 := set u1414 0 (entry s 3)
  have p30 : Run 30 _ ⟨u1415,1416,[f],recordImage s e ws1412⟩ := p29.snoc (step_load _ _ _ _ _ 0 10 0xffffffffffffff68 (0x200001f68) (entry s 3) lean_farms_1415 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f68) ws1412 (v := e.readU64 (0x200001f68)) rfl).trans (cd.source)))
  let ws1416 : List RecordWrite := ((.frame 0x200001f90),entry s 3) :: ws1412
  have p31 : Run 31 _ ⟨u1415,1417,[f],recordImage s e ws1416⟩ := p30.snoc (step_store _ _ _ _ _ 10 (.reg 0) 0xffffffffffffff90 (0x200001f90) (entry s 3) lean_farms_1416 (address_add _ _ _ w.stack rfl) (rfl))
  let u1417 := set u1415 0 (entry s 5)
  have p32 : Run 32 _ ⟨u1417,1418,[f],recordImage s e ws1416⟩ := p31.snoc (step_load _ _ _ _ _ 0 10 0xffffffffffffff80 (0x200001f80) (entry s 5) lean_farms_1417 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f80) ws1416 (v := e.readU64 (0x200001f80)) rfl).trans (cd.mint)))
  let ws1418 : List RecordWrite := ((.frame 0x200001f98),entry s 5) :: ws1416
  have p33 : Run 33 _ ⟨u1417,1419,[f],recordImage s e ws1418⟩ := p32.snoc (step_store _ _ _ _ _ 10 (.reg 0) 0xffffffffffffff98 (0x200001f98) (entry s 5) lean_farms_1418 (address_add _ _ _ w.stack rfl) (rfl))
  let u1419 := set u1417 0 (entry s 4)
  have p34 : Run 34 _ ⟨u1419,1420,[f],recordImage s e ws1418⟩ := p33.snoc (step_load _ _ _ _ _ 0 10 0xffffffffffffff88 (0x200001f88) (entry s 4) lean_farms_1419 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f88) ws1418 (v := e.readU64 (0x200001f88)) rfl).trans (cd.vault)))
  let ws1420 : List RecordWrite := ((.frame 0x200001fa0),entry s 4) :: ws1418
  have p35 : Run 35 _ ⟨u1419,1421,[f],recordImage s e ws1420⟩ := p34.snoc (step_store _ _ _ _ _ 10 (.reg 0) 0xffffffffffffffa0 (0x200001fa0) (entry s 4) lean_farms_1420 (address_add _ _ _ w.stack rfl) (rfl))
  let ws1421 : List RecordWrite := ((.frame 0x200001fa8),entry s 2) :: ws1420
  have p36 : Run 36 _ ⟨u1419,1422,[f],recordImage s e ws1421⟩ := p35.snoc (step_store _ _ _ _ _ 10 (.reg 8) 0xffffffffffffffa8 (0x200001fa8) (entry s 2) lean_farms_1421 (address_add _ _ _ w.stack rfl) (w.user))
  let u1422 := set u1419 1 (entry s 7)
  have p37 : Run 37 _ ⟨u1422,1423,[f],recordImage s e ws1421⟩ := p36.snoc (step_load _ _ _ _ _ 1 10 0xffffffffffffff78 (0x200001f78) (entry s 7) lean_farms_1422 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f78) ws1421 (v := e.readU64 (0x200001f78)) rfl).trans (cd.token)))
  let u1423 := set u1422 3 (deposit s)
  have p38 : Run 38 _ ⟨u1423,1424,[f],recordImage s e ws1421⟩ := p37.snoc (step_mov _ _ _ _ 3 (.reg 9) (deposit s) lean_farms_1423 (w.amount))
  let u1424 := set u1423 4 (stakeDecimals s)
  have p39 : Run 39 _ ⟨u1424,1425,[f],recordImage s e ws1421⟩ := p38.snoc (step_load _ _ _ _ _ 4 10 0xffffffffffffff58 (0x200001f58) (stakeDecimals s) lean_farms_1424 (address_add _ _ _ w.stack rfl) ((read_record hm full (.frame 0x200001f58) ws1421 (v := e.readU64 (0x200001f58)) rfl).trans (cd.decimals)))
  let u1425 := set u1424 5 (0x0)
  have p40 : Run 40 _ ⟨u1425,1426,[f],recordImage s e ws1421⟩ := p39.snoc (step_mov _ _ _ _ 5 (.imm 0x0) (0x0) lean_farms_1425 (rfl))
  exact ⟨u1425,rfl,rfl,rfl,rfl,rfl,w.user,w.amount,w.stack,finish_tail p40 tail⟩
end FarmAudit.Guard.Staking
