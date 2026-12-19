import FarmAudit.InvocationInput
namespace FarmAudit.Guard.Pay.Invoke
open LeanSVM Spec Spec.Built FarmSafety Parser
set_option maxRecDepth 12000
theorem start994 (x : Tx) (branch : x.route = .at994) (wire : Wire x.initial x.base) (r : Nat → UInt64) (fs : List Frame)
    (stack : fs.map Frame.ret = [147]) (pay : r 3 = x.amount) (farm : r 6 = x.account 0) (sp : r 10=0x200002000)
    (h : Halts lean_farms.insns ⟨r,994,fs,x.base⟩ (.exit 0 after)) : ∃ u gs, (∃ n, Run n ⟨r,994,fs,x.base⟩ ⟨u,442,gs,image x.base (writesEnterTransfer x)⟩) ∧ gs.map Frame.ret = [x.route.ret,147] ∧ RegsEnterTransfer x u ∧ Halts lean_farms.insns ⟨u,442,gs,image x.base (writesEnterTransfer x)⟩ (.exit 0 after) := by
  rcases x with ⟨initial,base,amount,k⟩
  cases branch
  let x : Tx := ⟨initial,base,amount,.at994⟩
  have beginRun := Run.zero (Mach.mk r 994 fs x.base)
  let u994 := set r 0 (0x200002000)
  have path994 : Run _ _ ⟨u994,995,fs,image x.base []⟩ := beginRun.snoc (step_mov r fs (image x.base []) _ _ _ _ lean_farms_994 sp)
  let u995 := set u994 0 (0x200001ef8)
  have path995 : Run _ _ ⟨u995,996,fs,image x.base []⟩ := path994.snoc (addImm 995 0 0xfffffffffffffef8 (0x200001ef8) u994 fs (image x.base []) lean_farms_995 (address_add (0x200002000) 0xfffffffffffffef8 (0x200001ef8) (show u994 0 = (0x200002000) from rfl) (rfl)))
  let xs996 := (StackWrite.word 0x200001ea8 (0x200001ef8)) :: []
  have path996 : Run _ _ ⟨u995,997,fs,image x.base xs996⟩ := path995.snoc (step_store u995 fs (image x.base []) _ _ _ _ _ 0x200001ea8 (0x200001ef8) lean_farms_996 (address_add (0x200002000) 0xfffffffffffffea8 (0x200001ea8) (show u995 10 = (0x200002000) from sp) (rfl)) rfl)
  let u997 := set u995 0 (x.account 4)
  have path997 : Run _ _ ⟨u997,998,fs,image x.base xs996⟩ := path996.snoc (step_load u995 fs (image x.base xs996) _ _ _ _ _ (0x200001ec8) (x.account 4) lean_farms_997 (address_add (0x200002000) 0xfffffffffffffec8 (0x200001ec8) (show u995 10 = (0x200002000) from sp) (rfl)) ((image_word x.base 0x200001ec8 xs996 (v := x.base.readU64 0x200001ec8) rfl).trans (wire .vault)))
  let xs998 := (StackWrite.word 0x200001ef8 (x.account 4)) :: xs996
  have path998 : Run _ _ ⟨u997,999,fs,image x.base xs998⟩ := path997.snoc (step_store u997 fs (image x.base xs996) _ _ _ _ _ 0x200001ef8 (x.account 4) lean_farms_998 (address_add (0x200002000) 0xfffffffffffffef8 (0x200001ef8) (show u997 10 = (0x200002000) from sp) (rfl)) rfl)
  let u999 := set u997 0 (x.account 5)
  have path999 : Run _ _ ⟨u999,1000,fs,image x.base xs998⟩ := path998.snoc (step_load u997 fs (image x.base xs998) _ _ _ _ _ (0x200001eb8) (x.account 5) lean_farms_999 (address_add (0x200002000) 0xfffffffffffffeb8 (0x200001eb8) (show u997 10 = (0x200002000) from sp) (rfl)) ((image_word x.base 0x200001eb8 xs998 (v := x.base.readU64 0x200001eb8) rfl).trans (wire .mint)))
  let xs1000 := (StackWrite.word 0x200001f00 (x.account 5)) :: xs998
  have path1000 : Run _ _ ⟨u999,1001,fs,image x.base xs1000⟩ := path999.snoc (step_store u999 fs (image x.base xs998) _ _ _ _ _ 0x200001f00 (x.account 5) lean_farms_1000 (address_add (0x200002000) 0xffffffffffffff00 (0x200001f00) (show u999 10 = (0x200002000) from sp) (rfl)) rfl)
  let u1001 := set u999 0 (x.account 3)
  have path1001 : Run _ _ ⟨u1001,1002,fs,image x.base xs1000⟩ := path1000.snoc (step_load u999 fs (image x.base xs1000) _ _ _ _ _ (0x200001ee8) (x.account 3) lean_farms_1001 (address_add (0x200002000) 0xfffffffffffffee8 (0x200001ee8) (show u999 10 = (0x200002000) from sp) (rfl)) ((image_word x.base 0x200001ee8 xs1000 (v := x.base.readU64 0x200001ee8) rfl).trans (wire .dest)))
  let xs1002 := (StackWrite.word 0x200001f08 (x.account 3)) :: xs1000
  have path1002 : Run _ _ ⟨u1001,1003,fs,image x.base xs1002⟩ := path1001.snoc (step_store u1001 fs (image x.base xs1000) _ _ _ _ _ 0x200001f08 (x.account 3) lean_farms_1002 (address_add (0x200002000) 0xffffffffffffff08 (0x200001f08) (show u1001 10 = (0x200002000) from sp) (rfl)) rfl)
  let u1003 := set u1001 0 (x.account 6)
  have path1003 : Run _ _ ⟨u1003,1004,fs,image x.base xs1002⟩ := path1002.snoc (step_load u1001 fs (image x.base xs1002) _ _ _ _ _ (0x200001ee0) (x.account 6) lean_farms_1003 (address_add (0x200002000) 0xfffffffffffffee0 (0x200001ee0) (show u1001 10 = (0x200002000) from sp) (rfl)) ((image_word x.base 0x200001ee0 xs1002 (v := x.base.readU64 0x200001ee0) rfl).trans (wire .auth)))
  let xs1004 := (StackWrite.word 0x200001f10 (x.account 6)) :: xs1002
  have path1004 : Run _ _ ⟨u1003,1005,fs,image x.base xs1004⟩ := path1003.snoc (step_store u1003 fs (image x.base xs1002) _ _ _ _ _ 0x200001f10 (x.account 6) lean_farms_1004 (address_add (0x200002000) 0xffffffffffffff10 (0x200001f10) (show u1003 10 = (0x200002000) from sp) (rfl)) rfl)
  let u1005 := set u1003 1 (0x200002000)
  have path1005 : Run _ _ ⟨u1005,1006,fs,image x.base xs1004⟩ := path1004.snoc (step_mov u1003 fs (image x.base xs1004) _ _ _ _ lean_farms_1005 sp)
  let u1006 := set u1005 1 (0x200001f18)
  have path1006 : Run _ _ ⟨u1006,1007,fs,image x.base xs1004⟩ := path1005.snoc (addImm 1006 1 0xffffffffffffff18 (0x200001f18) u1005 fs (image x.base xs1004) lean_farms_1006 (address_add (0x200002000) 0xffffffffffffff18 (0x200001f18) (show u1005 1 = (0x200002000) from rfl) (rfl)))
  let xs1007 := (StackWrite.four 0x200001f18 (0x6d726166).toUInt32) :: xs1004
  have path1007 : Run _ _ ⟨u1006,1008,fs,image x.base xs1007⟩ := path1006.snoc (step_store u1006 fs (image x.base xs1004) _ _ _ _ _ 0x200001f18 (0x6d726166) lean_farms_1007 (address_add (0x200002000) 0xffffffffffffff18 (0x200001f18) (show u1006 10 = (0x200002000) from sp) (rfl)) rfl)
  let u1008 := set u1006 4 (0x200002000)
  have path1008 : Run _ _ ⟨u1008,1009,fs,image x.base xs1007⟩ := path1007.snoc (step_mov u1006 fs (image x.base xs1007) _ _ _ _ lean_farms_1008 sp)
  let u1009 := set u1008 4 (0x200001f1c)
  have path1009 : Run _ _ ⟨u1009,1010,fs,image x.base xs1007⟩ := path1008.snoc (addImm 1009 4 0xffffffffffffff1c (0x200001f1c) u1008 fs (image x.base xs1007) lean_farms_1009 (address_add (0x200002000) 0xffffffffffffff1c (0x200001f1c) (show u1008 4 = (0x200002000) from rfl) (rfl)))
  let u1010 := set u1009 0 ((x.initial.readU8 (x.account 0 + 96)).toUInt64)
  have path1010 : Run _ _ ⟨u1010,1011,fs,image x.base xs1007⟩ := path1009.snoc (step_load u1009 fs (image x.base xs1007) _ _ _ _ _ (0x200001ef0) ((x.initial.readU8 (x.account 0 + 96)).toUInt64) lean_farms_1010 (address_add (0x200002000) 0xfffffffffffffef0 (0x200001ef0) (show u1009 10 = (0x200002000) from sp) (rfl)) ((image_word x.base 0x200001ef0 xs1007 (v := x.base.readU64 0x200001ef0) rfl).trans (wire .bump)))
  let xs1011 := (StackWrite.byte 0x200001f1c ((x.initial.readU8 (x.account 0 + 96)).toUInt64).toUInt8) :: xs1007
  have path1011 : Run _ _ ⟨u1010,1012,fs,image x.base xs1011⟩ := path1010.snoc (step_store u1010 fs (image x.base xs1007) _ _ _ _ _ 0x200001f1c ((x.initial.readU8 (x.account 0 + 96)).toUInt64) lean_farms_1011 (address_add (0x200002000) 0xffffffffffffff1c (0x200001f1c) (show u1010 10 = (0x200002000) from sp) (rfl)) rfl)
  let u1012 := set u1010 2 (0x200002000)
  have path1012 : Run _ _ ⟨u1012,1013,fs,image x.base xs1011⟩ := path1011.snoc (step_mov u1010 fs (image x.base xs1011) _ _ _ _ lean_farms_1012 sp)
  let u1013 := set u1012 2 (0x200001f20)
  have path1013 : Run _ _ ⟨u1013,1014,fs,image x.base xs1011⟩ := path1012.snoc (addImm 1013 2 0xffffffffffffff20 (0x200001f20) u1012 fs (image x.base xs1011) lean_farms_1013 (address_add (0x200002000) 0xffffffffffffff20 (0x200001f20) (show u1012 2 = (0x200002000) from rfl) (rfl)))
  let xs1014 := (StackWrite.word 0x200001f20 (0x200001f18)) :: xs1011
  have path1014 : Run _ _ ⟨u1013,1015,fs,image x.base xs1014⟩ := path1013.snoc (step_store u1013 fs (image x.base xs1011) _ _ _ _ _ 0x200001f20 (0x200001f18) lean_farms_1014 (address_add (0x200002000) 0xffffffffffffff20 (0x200001f20) (show u1013 10 = (0x200002000) from sp) (rfl)) rfl)
  let xs1015 := (StackWrite.word 0x200001f28 (0x4)) :: xs1014
  have path1015 : Run _ _ ⟨u1013,1016,fs,image x.base xs1015⟩ := path1014.snoc (step_store u1013 fs (image x.base xs1014) _ _ _ _ _ 0x200001f28 (0x4) lean_farms_1015 (address_add (0x200002000) 0xffffffffffffff28 (0x200001f28) (show u1013 10 = (0x200002000) from sp) (rfl)) rfl)
  let u1016 := set u1013 1 (x.account 0)
  have path1016 : Run _ _ ⟨u1016,1017,fs,image x.base xs1015⟩ := path1015.snoc (step_mov u1013 fs (image x.base xs1015) _ _ _ _ lean_farms_1016 farm)
  let u1017 := set u1016 1 (x.account 0 + 8)
  have path1017 : Run _ _ ⟨u1017,1018,fs,image x.base xs1015⟩ := path1016.snoc (addImm 1017 1 0x8 (x.account 0 + 8) u1016 fs (image x.base xs1015) lean_farms_1017 (address_add (x.account 0) 0x8 (x.account 0 + 8) (show u1016 1 = (x.account 0) from rfl) (rfl)))
  let xs1018 := (StackWrite.word 0x200001f30 (x.account 0 + 8)) :: xs1015
  have path1018 : Run _ _ ⟨u1017,1019,fs,image x.base xs1018⟩ := path1017.snoc (step_store u1017 fs (image x.base xs1015) _ _ _ _ _ 0x200001f30 (x.account 0 + 8) lean_farms_1018 (address_add (0x200002000) 0xffffffffffffff30 (0x200001f30) (show u1017 10 = (0x200002000) from sp) (rfl)) rfl)
  let xs1019 := (StackWrite.word 0x200001f38 (0x20)) :: xs1018
  have path1019 : Run _ _ ⟨u1017,1020,fs,image x.base xs1019⟩ := path1018.snoc (step_store u1017 fs (image x.base xs1018) _ _ _ _ _ 0x200001f38 (0x20) lean_farms_1019 (address_add (0x200002000) 0xffffffffffffff38 (0x200001f38) (show u1017 10 = (0x200002000) from sp) (rfl)) rfl)
  let xs1020 := (StackWrite.word 0x200001f40 (0x200001f1c)) :: xs1019
  have path1020 : Run _ _ ⟨u1017,1021,fs,image x.base xs1020⟩ := path1019.snoc (step_store u1017 fs (image x.base xs1019) _ _ _ _ _ 0x200001f40 (0x200001f1c) lean_farms_1020 (address_add (0x200002000) 0xffffffffffffff40 (0x200001f40) (show u1017 10 = (0x200002000) from sp) (rfl)) rfl)
  let xs1021 := (StackWrite.word 0x200001f48 (0x1)) :: xs1020
  have path1021 : Run _ _ ⟨u1017,1022,fs,image x.base xs1021⟩ := path1020.snoc (step_store u1017 fs (image x.base xs1020) _ _ _ _ _ 0x200001f48 (0x1) lean_farms_1021 (address_add (0x200002000) 0xffffffffffffff48 (0x200001f48) (show u1017 10 = (0x200002000) from sp) (rfl)) rfl)
  let u1022 := set u1017 1 (0x200002000)
  have path1022 : Run _ _ ⟨u1022,1023,fs,image x.base xs1021⟩ := path1021.snoc (step_mov u1017 fs (image x.base xs1021) _ _ _ _ lean_farms_1022 sp)
  let u1023 := set u1022 1 (0x200001f50)
  have path1023 : Run _ _ ⟨u1023,1024,fs,image x.base xs1021⟩ := path1022.snoc (addImm 1023 1 0xffffffffffffff50 (0x200001f50) u1022 fs (image x.base xs1021) lean_farms_1023 (address_add (0x200002000) 0xffffffffffffff50 (0x200001f50) (show u1022 1 = (0x200002000) from rfl) (rfl)))
  let xs1024 := (StackWrite.word 0x200001f50 (0x200001f20)) :: xs1021
  have path1024 : Run _ _ ⟨u1023,1025,fs,image x.base xs1024⟩ := path1023.snoc (step_store u1023 fs (image x.base xs1021) _ _ _ _ _ 0x200001f50 (0x200001f20) lean_farms_1024 (address_add (0x200002000) 0xffffffffffffff50 (0x200001f50) (show u1023 10 = (0x200002000) from sp) (rfl)) rfl)
  let xs1025 := (StackWrite.word 0x200001f58 (0x3)) :: xs1024
  have path1025 : Run _ _ ⟨u1023,1026,fs,image x.base xs1025⟩ := path1024.snoc (step_store u1023 fs (image x.base xs1024) _ _ _ _ _ 0x200001f58 (0x3) lean_farms_1025 (address_add (0x200002000) 0xffffffffffffff58 (0x200001f58) (show u1023 10 = (0x200002000) from sp) (rfl)) rfl)
  let u1026 := set u1023 2 (0x200001ef8)
  have path1026 : Run _ _ ⟨u1026,1027,fs,image x.base xs1025⟩ := path1025.snoc (step_load u1023 fs (image x.base xs1025) _ _ _ _ _ (0x200001ea8) (0x200001ef8) lean_farms_1026 (address_add (0x200002000) 0xfffffffffffffea8 (0x200001ea8) (show u1023 10 = (0x200002000) from sp) (rfl)) (image_word x.base 0x200001ea8 xs1025 (v := (0x200001ef8)) rfl))
  let u1027 := set u1026 4 ((x.initial.readU8 (x.account 5 + 132)).toUInt64)
  have path1027 : Run _ _ ⟨u1027,1028,fs,image x.base xs1025⟩ := path1026.snoc (step_load u1026 fs (image x.base xs1025) _ _ _ _ _ (0x200001ed0) ((x.initial.readU8 (x.account 5 + 132)).toUInt64) lean_farms_1027 (address_add (0x200002000) 0xfffffffffffffed0 (0x200001ed0) (show u1026 10 = (0x200002000) from sp) (rfl)) ((image_word x.base 0x200001ed0 xs1025 (v := x.base.readU64 0x200001ed0) rfl).trans (wire .decimals)))
  let u1028 := set u1027 5 (0x200001f50)
  have path1028 : Run _ _ ⟨u1028,1029,fs,image x.base xs1025⟩ := path1027.snoc (step_mov u1027 fs (image x.base xs1025) _ _ _ _ lean_farms_1028 rfl)
  let u1029 := set u1028 1 (x.account 7)
  have path1029 : Run _ _ ⟨u1029,1030,fs,image x.base xs1025⟩ := path1028.snoc (step_load u1028 fs (image x.base xs1025) _ _ _ _ _ (0x200001ed8) (x.account 7) lean_farms_1029 (address_add (0x200002000) 0xfffffffffffffed8 (0x200001ed8) (show u1028 10 = (0x200002000) from sp) (rfl)) ((image_word x.base 0x200001ed8 xs1025 (v := x.base.readU64 0x200001ed8) rfl).trans (wire .token)))
  have room1030 : fs.length + 1 < 64 := by
    have depth := congrArg List.length stack
    simp at depth
    omega
  let f1030 := callerFrame u1029 1031
  let entered1030 := set u1029 10 (u1029 10 + 4096)
  have sp1030 : entered1030 10 = (0x200003000) := address_add (0x200002000) 4096 (0x200003000) (show u1029 10 = (0x200002000) from sp) rfl
  have path1030 : Run _ _ ⟨entered1030,421,(f1030::fs),image x.base xs1025⟩ := path1029.snoc (pushCall 1030 421 u1029 fs (image x.base xs1025) lean_farms_1030 room1030)
  let xs421 := (StackWrite.word 0x200002ea0 (x.account 7)) :: xs1025
  have path421 : Run _ _ ⟨entered1030,422,(f1030::fs),image x.base xs421⟩ := path1030.snoc (step_store entered1030 (f1030::fs) (image x.base xs1025) _ _ _ _ _ 0x200002ea0 (x.account 7) lean_farms_421 (address_add (0x200003000) 0xfffffffffffffea0 (0x200002ea0) (show entered1030 10 = (0x200003000) from sp1030) (rfl)) rfl)
  let u422 := set entered1030 7 (0x200001f50)
  have path422 : Run _ _ ⟨u422,423,(f1030::fs),image x.base xs421⟩ := path421.snoc (step_mov entered1030 (f1030::fs) (image x.base xs421) _ _ _ _ lean_farms_422 rfl)
  let u423 := set u422 1 (x.account 4)
  have path423 : Run _ _ ⟨u423,424,(f1030::fs),image x.base xs421⟩ := path422.snoc (step_load u422 (f1030::fs) (image x.base xs421) _ _ _ _ _ (0x200001ef8) (x.account 4) lean_farms_423 (address_add (0x200001ef8) 0x0 (0x200001ef8) (show u422 2 = (0x200001ef8) from rfl) (UInt64.add_zero _)) (image_word x.base 0x200001ef8 xs421 (v := (x.account 4)) rfl))
  let u424 := set u423 8 (x.account 5)
  have path424 : Run _ _ ⟨u424,425,(f1030::fs),image x.base xs421⟩ := path423.snoc (step_load u423 (f1030::fs) (image x.base xs421) _ _ _ _ _ (0x200001f00) (x.account 5) lean_farms_424 (address_add (0x200001ef8) 0x8 (0x200001f00) (show u423 2 = (0x200001ef8) from rfl) (rfl)) (image_word x.base 0x200001f00 xs421 (v := (x.account 5)) rfl))
  let u425 := set u424 9 (x.account 3)
  have path425 : Run _ _ ⟨u425,426,(f1030::fs),image x.base xs421⟩ := path424.snoc (step_load u424 (f1030::fs) (image x.base xs421) _ _ _ _ _ (0x200001f08) (x.account 3) lean_farms_425 (address_add (0x200001ef8) 0x10 (0x200001f08) (show u424 2 = (0x200001ef8) from rfl) (rfl)) (image_word x.base 0x200001f08 xs421 (v := (x.account 3)) rfl))
  let u426 := set u425 6 (x.account 6)
  have path426 : Run _ _ ⟨u426,427,(f1030::fs),image x.base xs421⟩ := path425.snoc (step_load u425 (f1030::fs) (image x.base xs421) _ _ _ _ _ (0x200001f10) (x.account 6) lean_farms_426 (address_add (0x200001ef8) 0x18 (0x200001f10) (show u425 2 = (0x200001ef8) from rfl) (rfl)) (image_word x.base 0x200001f10 xs421 (v := (x.account 6)) rfl))
  let u427 := set u426 0 (0x200003000)
  have path427 : Run _ _ ⟨u427,428,(f1030::fs),image x.base xs421⟩ := path426.snoc (step_mov u426 (f1030::fs) (image x.base xs421) _ _ _ _ lean_farms_427 sp1030)
  let u428 := set u427 0 (0x200002ea8)
  have path428 : Run _ _ ⟨u428,429,(f1030::fs),image x.base xs421⟩ := path427.snoc (addImm 428 0 0xfffffffffffffea8 (0x200002ea8) u427 (f1030::fs) (image x.base xs421) lean_farms_428 (address_add (0x200003000) 0xfffffffffffffea8 (0x200002ea8) (show u427 0 = (0x200003000) from rfl) (rfl)))
  let xs429 := (StackWrite.word 0x200002e98 (0x200002ea8)) :: xs421
  have path429 : Run _ _ ⟨u428,430,(f1030::fs),image x.base xs429⟩ := path428.snoc (step_store u428 (f1030::fs) (image x.base xs421) _ _ _ _ _ 0x200002e98 (0x200002ea8) lean_farms_429 (address_add (0x200003000) 0xfffffffffffffe98 (0x200002e98) (show u428 10 = (0x200003000) from sp1030) (rfl)) rfl)
  let u430 := set u428 0 (0x200003000)
  have path430 : Run _ _ ⟨u430,431,(f1030::fs),image x.base xs429⟩ := path429.snoc (step_mov u428 (f1030::fs) (image x.base xs429) _ _ _ _ lean_farms_430 sp1030)
  let u431 := set u430 0 (0x200002ed0)
  have path431 : Run _ _ ⟨u431,432,(f1030::fs),image x.base xs429⟩ := path430.snoc (addImm 431 0 0xfffffffffffffed0 (0x200002ed0) u430 (f1030::fs) (image x.base xs429) lean_farms_431 (address_add (0x200003000) 0xfffffffffffffed0 (0x200002ed0) (show u430 0 = (0x200003000) from rfl) (rfl)))
  let xs432 := (StackWrite.word 0x200002e90 (0x200002ed0)) :: xs429
  have path432 : Run _ _ ⟨u431,433,(f1030::fs),image x.base xs432⟩ := path431.snoc (step_store u431 (f1030::fs) (image x.base xs429) _ _ _ _ _ 0x200002e90 (0x200002ed0) lean_farms_432 (address_add (0x200003000) 0xfffffffffffffe90 (0x200002e90) (show u431 10 = (0x200003000) from sp1030) (rfl)) rfl)
  let u433 := set u431 0 (0x200003000)
  have path433 : Run _ _ ⟨u433,434,(f1030::fs),image x.base xs432⟩ := path432.snoc (step_mov u431 (f1030::fs) (image x.base xs432) _ _ _ _ lean_farms_433 sp1030)
  let u434 := set u433 0 (0x200002f10)
  have path434 : Run _ _ ⟨u434,435,(f1030::fs),image x.base xs432⟩ := path433.snoc (addImm 434 0 0xffffffffffffff10 (0x200002f10) u433 (f1030::fs) (image x.base xs432) lean_farms_434 (address_add (0x200003000) 0xffffffffffffff10 (0x200002f10) (show u433 0 = (0x200003000) from rfl) (rfl)))
  let xs435 := (StackWrite.word 0x200002e88 (0x200002f10)) :: xs432
  have path435 : Run _ _ ⟨u434,436,(f1030::fs),image x.base xs435⟩ := path434.snoc (step_store u434 (f1030::fs) (image x.base xs432) _ _ _ _ _ 0x200002e88 (0x200002f10) lean_farms_435 (address_add (0x200003000) 0xfffffffffffffe88 (0x200002e88) (show u434 10 = (0x200003000) from sp1030) (rfl)) rfl)
  let u436 := set u434 0 (0x200003000)
  have path436 : Run _ _ ⟨u436,437,(f1030::fs),image x.base xs435⟩ := path435.snoc (step_mov u434 (f1030::fs) (image x.base xs435) _ _ _ _ lean_farms_436 sp1030)
  let u437 := set u436 0 (0x200002ff0)
  have path437 : Run _ _ ⟨u437,438,(f1030::fs),image x.base xs435⟩ := path436.snoc (addImm 437 0 0xfffffffffffffff0 (0x200002ff0) u436 (f1030::fs) (image x.base xs435) lean_farms_437 (address_add (0x200003000) 0xfffffffffffffff0 (0x200002ff0) (show u436 0 = (0x200003000) from rfl) (rfl)))
  let xs438 := (StackWrite.word 0x200002e80 (0x200002ff0)) :: xs435
  have path438 : Run _ _ ⟨u437,439,(f1030::fs),image x.base xs438⟩ := path437.snoc (step_store u437 (f1030::fs) (image x.base xs435) _ _ _ _ _ 0x200002e80 (0x200002ff0) lean_farms_438 (address_add (0x200003000) 0xfffffffffffffe80 (0x200002e80) (show u437 10 = (0x200003000) from sp1030) (rfl)) rfl)
  let xs439 := (StackWrite.byte 0x200002ff0 (0xc).toUInt8) :: xs438
  have path439 : Run _ _ ⟨u437,440,(f1030::fs),image x.base xs439⟩ := path438.snoc (step_store u437 (f1030::fs) (image x.base xs438) _ _ _ _ _ 0x200002ff0 (0xc) lean_farms_439 (address_add (0x200003000) 0xfffffffffffffff0 (0x200002ff0) (show u437 10 = (0x200003000) from sp1030) (rfl)) rfl)
  let xs440 := (StackWrite.word 0x200002ff1 (x.amount)) :: xs439
  have path440 : Run _ _ ⟨u437,441,(f1030::fs),image x.base xs440⟩ := path439.snoc (step_store u437 (f1030::fs) (image x.base xs439) _ _ _ _ _ 0x200002ff1 (x.amount) lean_farms_440 (address_add (0x200003000) 0xfffffffffffffff1 (0x200002ff1) (show u437 10 = (0x200003000) from sp1030) (rfl)) pay)
  let xs441 := (StackWrite.byte 0x200002ff9 ((x.initial.readU8 (x.account 5 + 132)).toUInt64).toUInt8) :: xs440
  have path441 : Run _ _ ⟨u437,442,(f1030::fs),image x.base xs441⟩ := path440.snoc (step_store u437 (f1030::fs) (image x.base xs440) _ _ _ _ _ 0x200002ff9 ((x.initial.readU8 (x.account 5 + 132)).toUInt64) lean_farms_441 (address_add (0x200003000) 0xfffffffffffffff9 (0x200002ff9) (show u437 10 = (0x200003000) from sp1030) (rfl)) rfl)
  have stackOut : (f1030::fs).map Frame.ret = [1031,147] := congrArg (1031 :: ·) stack
  exact ⟨u437,(f1030::fs),⟨_,path441⟩,stackOut,⟨rfl,rfl,rfl,pay,rfl,rfl,rfl,rfl,rfl,rfl,sp1030⟩,residual path441 h⟩
end FarmAudit.Guard.Pay.Invoke
