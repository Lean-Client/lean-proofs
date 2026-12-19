import FarmAudit.InvocationInput
namespace FarmAudit.Guard.Pay.Invoke
open LeanSVM Spec Spec.Built FarmSafety Parser
set_option maxRecDepth 12000
theorem start1055 (x : Tx) (branch : x.route = .at1055) (wire : Wire x.initial x.base) (r : Nat → UInt64) (fs : List Frame)
    (stack : fs.map Frame.ret = [147]) (pay : r 3 = x.amount) (farm : r 6 = x.account 0) (sp : r 10=0x200002000)
    (h : Halts lean_farms.insns ⟨r,1055,fs,x.base⟩ (.exit 0 after)) : ∃ u gs, (∃ n, Run n ⟨r,1055,fs,x.base⟩ ⟨u,442,gs,image x.base (writesEnterTransfer x)⟩) ∧ gs.map Frame.ret = [x.route.ret,147] ∧ RegsEnterTransfer x u ∧ Halts lean_farms.insns ⟨u,442,gs,image x.base (writesEnterTransfer x)⟩ (.exit 0 after) := by
  rcases x with ⟨initial,base,amount,k⟩
  cases branch
  let x : Tx := ⟨initial,base,amount,.at1055⟩
  have beginRun := Run.zero (Mach.mk r 1055 fs x.base)
  let u1055 := set r 0 (0x200002000)
  have path1055 : Run _ _ ⟨u1055,1056,fs,image x.base []⟩ := beginRun.snoc (step_mov r fs (image x.base []) _ _ _ _ lean_farms_1055 sp)
  let u1056 := set u1055 0 (0x200001f68)
  have path1056 : Run _ _ ⟨u1056,1057,fs,image x.base []⟩ := path1055.snoc (addImm 1056 0 0xffffffffffffff68 (0x200001f68) u1055 fs (image x.base []) lean_farms_1056 (address_add (0x200002000) 0xffffffffffffff68 (0x200001f68) (show u1055 0 = (0x200002000) from rfl) (rfl)))
  let xs1057 := (StackWrite.word 0x200001e98 (0x200001f68)) :: []
  have path1057 : Run _ _ ⟨u1056,1058,fs,image x.base xs1057⟩ := path1056.snoc (step_store u1056 fs (image x.base []) _ _ _ _ _ 0x200001e98 (0x200001f68) lean_farms_1057 (address_add (0x200002000) 0xfffffffffffffe98 (0x200001e98) (show u1056 10 = (0x200002000) from sp) (rfl)) rfl)
  let u1058 := set u1056 0 (x.account 4)
  have path1058 : Run _ _ ⟨u1058,1059,fs,image x.base xs1057⟩ := path1057.snoc (step_load u1056 fs (image x.base xs1057) _ _ _ _ _ (0x200001ec8) (x.account 4) lean_farms_1058 (address_add (0x200002000) 0xfffffffffffffec8 (0x200001ec8) (show u1056 10 = (0x200002000) from sp) (rfl)) ((image_word x.base 0x200001ec8 xs1057 (v := x.base.readU64 0x200001ec8) rfl).trans (wire .vault)))
  let xs1059 := (StackWrite.word 0x200001f68 (x.account 4)) :: xs1057
  have path1059 : Run _ _ ⟨u1058,1060,fs,image x.base xs1059⟩ := path1058.snoc (step_store u1058 fs (image x.base xs1057) _ _ _ _ _ 0x200001f68 (x.account 4) lean_farms_1059 (address_add (0x200002000) 0xffffffffffffff68 (0x200001f68) (show u1058 10 = (0x200002000) from sp) (rfl)) rfl)
  let u1060 := set u1058 0 (x.account 5)
  have path1060 : Run _ _ ⟨u1060,1061,fs,image x.base xs1059⟩ := path1059.snoc (step_load u1058 fs (image x.base xs1059) _ _ _ _ _ (0x200001eb8) (x.account 5) lean_farms_1060 (address_add (0x200002000) 0xfffffffffffffeb8 (0x200001eb8) (show u1058 10 = (0x200002000) from sp) (rfl)) ((image_word x.base 0x200001eb8 xs1059 (v := x.base.readU64 0x200001eb8) rfl).trans (wire .mint)))
  let xs1061 := (StackWrite.word 0x200001f70 (x.account 5)) :: xs1059
  have path1061 : Run _ _ ⟨u1060,1062,fs,image x.base xs1061⟩ := path1060.snoc (step_store u1060 fs (image x.base xs1059) _ _ _ _ _ 0x200001f70 (x.account 5) lean_farms_1061 (address_add (0x200002000) 0xffffffffffffff70 (0x200001f70) (show u1060 10 = (0x200002000) from sp) (rfl)) rfl)
  let u1062 := set u1060 0 (x.account 3)
  have path1062 : Run _ _ ⟨u1062,1063,fs,image x.base xs1061⟩ := path1061.snoc (step_load u1060 fs (image x.base xs1061) _ _ _ _ _ (0x200001ee8) (x.account 3) lean_farms_1062 (address_add (0x200002000) 0xfffffffffffffee8 (0x200001ee8) (show u1060 10 = (0x200002000) from sp) (rfl)) ((image_word x.base 0x200001ee8 xs1061 (v := x.base.readU64 0x200001ee8) rfl).trans (wire .dest)))
  let xs1063 := (StackWrite.word 0x200001f78 (x.account 3)) :: xs1061
  have path1063 : Run _ _ ⟨u1062,1064,fs,image x.base xs1063⟩ := path1062.snoc (step_store u1062 fs (image x.base xs1061) _ _ _ _ _ 0x200001f78 (x.account 3) lean_farms_1063 (address_add (0x200002000) 0xffffffffffffff78 (0x200001f78) (show u1062 10 = (0x200002000) from sp) (rfl)) rfl)
  let u1064 := set u1062 0 (x.account 6)
  have path1064 : Run _ _ ⟨u1064,1065,fs,image x.base xs1063⟩ := path1063.snoc (step_load u1062 fs (image x.base xs1063) _ _ _ _ _ (0x200001ee0) (x.account 6) lean_farms_1064 (address_add (0x200002000) 0xfffffffffffffee0 (0x200001ee0) (show u1062 10 = (0x200002000) from sp) (rfl)) ((image_word x.base 0x200001ee0 xs1063 (v := x.base.readU64 0x200001ee0) rfl).trans (wire .auth)))
  let xs1065 := (StackWrite.word 0x200001f80 (x.account 6)) :: xs1063
  have path1065 : Run _ _ ⟨u1064,1066,fs,image x.base xs1065⟩ := path1064.snoc (step_store u1064 fs (image x.base xs1063) _ _ _ _ _ 0x200001f80 (x.account 6) lean_farms_1065 (address_add (0x200002000) 0xffffffffffffff80 (0x200001f80) (show u1064 10 = (0x200002000) from sp) (rfl)) rfl)
  let u1066 := set u1064 1 (0x200002000)
  have path1066 : Run _ _ ⟨u1066,1067,fs,image x.base xs1065⟩ := path1065.snoc (step_mov u1064 fs (image x.base xs1065) _ _ _ _ lean_farms_1066 sp)
  let u1067 := set u1066 1 (0x200001f88)
  have path1067 : Run _ _ ⟨u1067,1068,fs,image x.base xs1065⟩ := path1066.snoc (addImm 1067 1 0xffffffffffffff88 (0x200001f88) u1066 fs (image x.base xs1065) lean_farms_1067 (address_add (0x200002000) 0xffffffffffffff88 (0x200001f88) (show u1066 1 = (0x200002000) from rfl) (rfl)))
  let xs1068 := (StackWrite.four 0x200001f88 (0x6d726166).toUInt32) :: xs1065
  have path1068 : Run _ _ ⟨u1067,1069,fs,image x.base xs1068⟩ := path1067.snoc (step_store u1067 fs (image x.base xs1065) _ _ _ _ _ 0x200001f88 (0x6d726166) lean_farms_1068 (address_add (0x200002000) 0xffffffffffffff88 (0x200001f88) (show u1067 10 = (0x200002000) from sp) (rfl)) rfl)
  let u1069 := set u1067 4 (0x200002000)
  have path1069 : Run _ _ ⟨u1069,1070,fs,image x.base xs1068⟩ := path1068.snoc (step_mov u1067 fs (image x.base xs1068) _ _ _ _ lean_farms_1069 sp)
  let u1070 := set u1069 4 (0x200001f8c)
  have path1070 : Run _ _ ⟨u1070,1071,fs,image x.base xs1068⟩ := path1069.snoc (addImm 1070 4 0xffffffffffffff8c (0x200001f8c) u1069 fs (image x.base xs1068) lean_farms_1070 (address_add (0x200002000) 0xffffffffffffff8c (0x200001f8c) (show u1069 4 = (0x200002000) from rfl) (rfl)))
  let u1071 := set u1070 0 ((x.initial.readU8 (x.account 0 + 96)).toUInt64)
  have path1071 : Run _ _ ⟨u1071,1072,fs,image x.base xs1068⟩ := path1070.snoc (step_load u1070 fs (image x.base xs1068) _ _ _ _ _ (0x200001ef0) ((x.initial.readU8 (x.account 0 + 96)).toUInt64) lean_farms_1071 (address_add (0x200002000) 0xfffffffffffffef0 (0x200001ef0) (show u1070 10 = (0x200002000) from sp) (rfl)) ((image_word x.base 0x200001ef0 xs1068 (v := x.base.readU64 0x200001ef0) rfl).trans (wire .bump)))
  let xs1072 := (StackWrite.byte 0x200001f8c ((x.initial.readU8 (x.account 0 + 96)).toUInt64).toUInt8) :: xs1068
  have path1072 : Run _ _ ⟨u1071,1073,fs,image x.base xs1072⟩ := path1071.snoc (step_store u1071 fs (image x.base xs1068) _ _ _ _ _ 0x200001f8c ((x.initial.readU8 (x.account 0 + 96)).toUInt64) lean_farms_1072 (address_add (0x200002000) 0xffffffffffffff8c (0x200001f8c) (show u1071 10 = (0x200002000) from sp) (rfl)) rfl)
  let u1073 := set u1071 2 (0x200002000)
  have path1073 : Run _ _ ⟨u1073,1074,fs,image x.base xs1072⟩ := path1072.snoc (step_mov u1071 fs (image x.base xs1072) _ _ _ _ lean_farms_1073 sp)
  let u1074 := set u1073 2 (0x200001f90)
  have path1074 : Run _ _ ⟨u1074,1075,fs,image x.base xs1072⟩ := path1073.snoc (addImm 1074 2 0xffffffffffffff90 (0x200001f90) u1073 fs (image x.base xs1072) lean_farms_1074 (address_add (0x200002000) 0xffffffffffffff90 (0x200001f90) (show u1073 2 = (0x200002000) from rfl) (rfl)))
  let xs1075 := (StackWrite.word 0x200001f90 (0x200001f88)) :: xs1072
  have path1075 : Run _ _ ⟨u1074,1076,fs,image x.base xs1075⟩ := path1074.snoc (step_store u1074 fs (image x.base xs1072) _ _ _ _ _ 0x200001f90 (0x200001f88) lean_farms_1075 (address_add (0x200002000) 0xffffffffffffff90 (0x200001f90) (show u1074 10 = (0x200002000) from sp) (rfl)) rfl)
  let xs1076 := (StackWrite.word 0x200001f98 (0x4)) :: xs1075
  have path1076 : Run _ _ ⟨u1074,1077,fs,image x.base xs1076⟩ := path1075.snoc (step_store u1074 fs (image x.base xs1075) _ _ _ _ _ 0x200001f98 (0x4) lean_farms_1076 (address_add (0x200002000) 0xffffffffffffff98 (0x200001f98) (show u1074 10 = (0x200002000) from sp) (rfl)) rfl)
  let u1077 := set u1074 1 (x.account 0)
  have path1077 : Run _ _ ⟨u1077,1078,fs,image x.base xs1076⟩ := path1076.snoc (step_mov u1074 fs (image x.base xs1076) _ _ _ _ lean_farms_1077 farm)
  let u1078 := set u1077 1 (x.account 0 + 8)
  have path1078 : Run _ _ ⟨u1078,1079,fs,image x.base xs1076⟩ := path1077.snoc (addImm 1078 1 0x8 (x.account 0 + 8) u1077 fs (image x.base xs1076) lean_farms_1078 (address_add (x.account 0) 0x8 (x.account 0 + 8) (show u1077 1 = (x.account 0) from rfl) (rfl)))
  let xs1079 := (StackWrite.word 0x200001fa0 (x.account 0 + 8)) :: xs1076
  have path1079 : Run _ _ ⟨u1078,1080,fs,image x.base xs1079⟩ := path1078.snoc (step_store u1078 fs (image x.base xs1076) _ _ _ _ _ 0x200001fa0 (x.account 0 + 8) lean_farms_1079 (address_add (0x200002000) 0xffffffffffffffa0 (0x200001fa0) (show u1078 10 = (0x200002000) from sp) (rfl)) rfl)
  let xs1080 := (StackWrite.word 0x200001fa8 (0x20)) :: xs1079
  have path1080 : Run _ _ ⟨u1078,1081,fs,image x.base xs1080⟩ := path1079.snoc (step_store u1078 fs (image x.base xs1079) _ _ _ _ _ 0x200001fa8 (0x20) lean_farms_1080 (address_add (0x200002000) 0xffffffffffffffa8 (0x200001fa8) (show u1078 10 = (0x200002000) from sp) (rfl)) rfl)
  let xs1081 := (StackWrite.word 0x200001fb0 (0x200001f8c)) :: xs1080
  have path1081 : Run _ _ ⟨u1078,1082,fs,image x.base xs1081⟩ := path1080.snoc (step_store u1078 fs (image x.base xs1080) _ _ _ _ _ 0x200001fb0 (0x200001f8c) lean_farms_1081 (address_add (0x200002000) 0xffffffffffffffb0 (0x200001fb0) (show u1078 10 = (0x200002000) from sp) (rfl)) rfl)
  let xs1082 := (StackWrite.word 0x200001fb8 (0x1)) :: xs1081
  have path1082 : Run _ _ ⟨u1078,1083,fs,image x.base xs1082⟩ := path1081.snoc (step_store u1078 fs (image x.base xs1081) _ _ _ _ _ 0x200001fb8 (0x1) lean_farms_1082 (address_add (0x200002000) 0xffffffffffffffb8 (0x200001fb8) (show u1078 10 = (0x200002000) from sp) (rfl)) rfl)
  let u1083 := set u1078 1 (0x200002000)
  have path1083 : Run _ _ ⟨u1083,1084,fs,image x.base xs1082⟩ := path1082.snoc (step_mov u1078 fs (image x.base xs1082) _ _ _ _ lean_farms_1083 sp)
  let u1084 := set u1083 1 (0x200001fc0)
  have path1084 : Run _ _ ⟨u1084,1085,fs,image x.base xs1082⟩ := path1083.snoc (addImm 1084 1 0xffffffffffffffc0 (0x200001fc0) u1083 fs (image x.base xs1082) lean_farms_1084 (address_add (0x200002000) 0xffffffffffffffc0 (0x200001fc0) (show u1083 1 = (0x200002000) from rfl) (rfl)))
  let xs1085 := (StackWrite.word 0x200001fc0 (0x200001f90)) :: xs1082
  have path1085 : Run _ _ ⟨u1084,1086,fs,image x.base xs1085⟩ := path1084.snoc (step_store u1084 fs (image x.base xs1082) _ _ _ _ _ 0x200001fc0 (0x200001f90) lean_farms_1085 (address_add (0x200002000) 0xffffffffffffffc0 (0x200001fc0) (show u1084 10 = (0x200002000) from sp) (rfl)) rfl)
  let xs1086 := (StackWrite.word 0x200001fc8 (0x3)) :: xs1085
  have path1086 : Run _ _ ⟨u1084,1087,fs,image x.base xs1086⟩ := path1085.snoc (step_store u1084 fs (image x.base xs1085) _ _ _ _ _ 0x200001fc8 (0x3) lean_farms_1086 (address_add (0x200002000) 0xffffffffffffffc8 (0x200001fc8) (show u1084 10 = (0x200002000) from sp) (rfl)) rfl)
  let u1087 := set u1084 2 (0x200001f68)
  have path1087 : Run _ _ ⟨u1087,1088,fs,image x.base xs1086⟩ := path1086.snoc (step_load u1084 fs (image x.base xs1086) _ _ _ _ _ (0x200001e98) (0x200001f68) lean_farms_1087 (address_add (0x200002000) 0xfffffffffffffe98 (0x200001e98) (show u1084 10 = (0x200002000) from sp) (rfl)) (image_word x.base 0x200001e98 xs1086 (v := (0x200001f68)) rfl))
  let u1088 := set u1087 4 ((x.initial.readU8 (x.account 5 + 132)).toUInt64)
  have path1088 : Run _ _ ⟨u1088,1089,fs,image x.base xs1086⟩ := path1087.snoc (step_load u1087 fs (image x.base xs1086) _ _ _ _ _ (0x200001ed0) ((x.initial.readU8 (x.account 5 + 132)).toUInt64) lean_farms_1088 (address_add (0x200002000) 0xfffffffffffffed0 (0x200001ed0) (show u1087 10 = (0x200002000) from sp) (rfl)) ((image_word x.base 0x200001ed0 xs1086 (v := x.base.readU64 0x200001ed0) rfl).trans (wire .decimals)))
  let u1089 := set u1088 5 (0x200001fc0)
  have path1089 : Run _ _ ⟨u1089,1090,fs,image x.base xs1086⟩ := path1088.snoc (step_mov u1088 fs (image x.base xs1086) _ _ _ _ lean_farms_1089 rfl)
  let u1090 := set u1089 1 (x.account 7)
  have path1090 : Run _ _ ⟨u1090,1091,fs,image x.base xs1086⟩ := path1089.snoc (step_load u1089 fs (image x.base xs1086) _ _ _ _ _ (0x200001ed8) (x.account 7) lean_farms_1090 (address_add (0x200002000) 0xfffffffffffffed8 (0x200001ed8) (show u1089 10 = (0x200002000) from sp) (rfl)) ((image_word x.base 0x200001ed8 xs1086 (v := x.base.readU64 0x200001ed8) rfl).trans (wire .token)))
  have room1091 : fs.length + 1 < 64 := by
    have depth := congrArg List.length stack
    simp at depth
    omega
  let f1091 := callerFrame u1090 1092
  let entered1091 := set u1090 10 (u1090 10 + 4096)
  have sp1091 : entered1091 10 = (0x200003000) := address_add (0x200002000) 4096 (0x200003000) (show u1090 10 = (0x200002000) from sp) rfl
  have path1091 : Run _ _ ⟨entered1091,421,(f1091::fs),image x.base xs1086⟩ := path1090.snoc (pushCall 1091 421 u1090 fs (image x.base xs1086) lean_farms_1091 room1091)
  let xs421 := (StackWrite.word 0x200002ea0 (x.account 7)) :: xs1086
  have path421 : Run _ _ ⟨entered1091,422,(f1091::fs),image x.base xs421⟩ := path1091.snoc (step_store entered1091 (f1091::fs) (image x.base xs1086) _ _ _ _ _ 0x200002ea0 (x.account 7) lean_farms_421 (address_add (0x200003000) 0xfffffffffffffea0 (0x200002ea0) (show entered1091 10 = (0x200003000) from sp1091) (rfl)) rfl)
  let u422 := set entered1091 7 (0x200001fc0)
  have path422 : Run _ _ ⟨u422,423,(f1091::fs),image x.base xs421⟩ := path421.snoc (step_mov entered1091 (f1091::fs) (image x.base xs421) _ _ _ _ lean_farms_422 rfl)
  let u423 := set u422 1 (x.account 4)
  have path423 : Run _ _ ⟨u423,424,(f1091::fs),image x.base xs421⟩ := path422.snoc (step_load u422 (f1091::fs) (image x.base xs421) _ _ _ _ _ (0x200001f68) (x.account 4) lean_farms_423 (address_add (0x200001f68) 0x0 (0x200001f68) (show u422 2 = (0x200001f68) from rfl) (UInt64.add_zero _)) (image_word x.base 0x200001f68 xs421 (v := (x.account 4)) rfl))
  let u424 := set u423 8 (x.account 5)
  have path424 : Run _ _ ⟨u424,425,(f1091::fs),image x.base xs421⟩ := path423.snoc (step_load u423 (f1091::fs) (image x.base xs421) _ _ _ _ _ (0x200001f70) (x.account 5) lean_farms_424 (address_add (0x200001f68) 0x8 (0x200001f70) (show u423 2 = (0x200001f68) from rfl) (rfl)) (image_word x.base 0x200001f70 xs421 (v := (x.account 5)) rfl))
  let u425 := set u424 9 (x.account 3)
  have path425 : Run _ _ ⟨u425,426,(f1091::fs),image x.base xs421⟩ := path424.snoc (step_load u424 (f1091::fs) (image x.base xs421) _ _ _ _ _ (0x200001f78) (x.account 3) lean_farms_425 (address_add (0x200001f68) 0x10 (0x200001f78) (show u424 2 = (0x200001f68) from rfl) (rfl)) (image_word x.base 0x200001f78 xs421 (v := (x.account 3)) rfl))
  let u426 := set u425 6 (x.account 6)
  have path426 : Run _ _ ⟨u426,427,(f1091::fs),image x.base xs421⟩ := path425.snoc (step_load u425 (f1091::fs) (image x.base xs421) _ _ _ _ _ (0x200001f80) (x.account 6) lean_farms_426 (address_add (0x200001f68) 0x18 (0x200001f80) (show u425 2 = (0x200001f68) from rfl) (rfl)) (image_word x.base 0x200001f80 xs421 (v := (x.account 6)) rfl))
  let u427 := set u426 0 (0x200003000)
  have path427 : Run _ _ ⟨u427,428,(f1091::fs),image x.base xs421⟩ := path426.snoc (step_mov u426 (f1091::fs) (image x.base xs421) _ _ _ _ lean_farms_427 sp1091)
  let u428 := set u427 0 (0x200002ea8)
  have path428 : Run _ _ ⟨u428,429,(f1091::fs),image x.base xs421⟩ := path427.snoc (addImm 428 0 0xfffffffffffffea8 (0x200002ea8) u427 (f1091::fs) (image x.base xs421) lean_farms_428 (address_add (0x200003000) 0xfffffffffffffea8 (0x200002ea8) (show u427 0 = (0x200003000) from rfl) (rfl)))
  let xs429 := (StackWrite.word 0x200002e98 (0x200002ea8)) :: xs421
  have path429 : Run _ _ ⟨u428,430,(f1091::fs),image x.base xs429⟩ := path428.snoc (step_store u428 (f1091::fs) (image x.base xs421) _ _ _ _ _ 0x200002e98 (0x200002ea8) lean_farms_429 (address_add (0x200003000) 0xfffffffffffffe98 (0x200002e98) (show u428 10 = (0x200003000) from sp1091) (rfl)) rfl)
  let u430 := set u428 0 (0x200003000)
  have path430 : Run _ _ ⟨u430,431,(f1091::fs),image x.base xs429⟩ := path429.snoc (step_mov u428 (f1091::fs) (image x.base xs429) _ _ _ _ lean_farms_430 sp1091)
  let u431 := set u430 0 (0x200002ed0)
  have path431 : Run _ _ ⟨u431,432,(f1091::fs),image x.base xs429⟩ := path430.snoc (addImm 431 0 0xfffffffffffffed0 (0x200002ed0) u430 (f1091::fs) (image x.base xs429) lean_farms_431 (address_add (0x200003000) 0xfffffffffffffed0 (0x200002ed0) (show u430 0 = (0x200003000) from rfl) (rfl)))
  let xs432 := (StackWrite.word 0x200002e90 (0x200002ed0)) :: xs429
  have path432 : Run _ _ ⟨u431,433,(f1091::fs),image x.base xs432⟩ := path431.snoc (step_store u431 (f1091::fs) (image x.base xs429) _ _ _ _ _ 0x200002e90 (0x200002ed0) lean_farms_432 (address_add (0x200003000) 0xfffffffffffffe90 (0x200002e90) (show u431 10 = (0x200003000) from sp1091) (rfl)) rfl)
  let u433 := set u431 0 (0x200003000)
  have path433 : Run _ _ ⟨u433,434,(f1091::fs),image x.base xs432⟩ := path432.snoc (step_mov u431 (f1091::fs) (image x.base xs432) _ _ _ _ lean_farms_433 sp1091)
  let u434 := set u433 0 (0x200002f10)
  have path434 : Run _ _ ⟨u434,435,(f1091::fs),image x.base xs432⟩ := path433.snoc (addImm 434 0 0xffffffffffffff10 (0x200002f10) u433 (f1091::fs) (image x.base xs432) lean_farms_434 (address_add (0x200003000) 0xffffffffffffff10 (0x200002f10) (show u433 0 = (0x200003000) from rfl) (rfl)))
  let xs435 := (StackWrite.word 0x200002e88 (0x200002f10)) :: xs432
  have path435 : Run _ _ ⟨u434,436,(f1091::fs),image x.base xs435⟩ := path434.snoc (step_store u434 (f1091::fs) (image x.base xs432) _ _ _ _ _ 0x200002e88 (0x200002f10) lean_farms_435 (address_add (0x200003000) 0xfffffffffffffe88 (0x200002e88) (show u434 10 = (0x200003000) from sp1091) (rfl)) rfl)
  let u436 := set u434 0 (0x200003000)
  have path436 : Run _ _ ⟨u436,437,(f1091::fs),image x.base xs435⟩ := path435.snoc (step_mov u434 (f1091::fs) (image x.base xs435) _ _ _ _ lean_farms_436 sp1091)
  let u437 := set u436 0 (0x200002ff0)
  have path437 : Run _ _ ⟨u437,438,(f1091::fs),image x.base xs435⟩ := path436.snoc (addImm 437 0 0xfffffffffffffff0 (0x200002ff0) u436 (f1091::fs) (image x.base xs435) lean_farms_437 (address_add (0x200003000) 0xfffffffffffffff0 (0x200002ff0) (show u436 0 = (0x200003000) from rfl) (rfl)))
  let xs438 := (StackWrite.word 0x200002e80 (0x200002ff0)) :: xs435
  have path438 : Run _ _ ⟨u437,439,(f1091::fs),image x.base xs438⟩ := path437.snoc (step_store u437 (f1091::fs) (image x.base xs435) _ _ _ _ _ 0x200002e80 (0x200002ff0) lean_farms_438 (address_add (0x200003000) 0xfffffffffffffe80 (0x200002e80) (show u437 10 = (0x200003000) from sp1091) (rfl)) rfl)
  let xs439 := (StackWrite.byte 0x200002ff0 (0xc).toUInt8) :: xs438
  have path439 : Run _ _ ⟨u437,440,(f1091::fs),image x.base xs439⟩ := path438.snoc (step_store u437 (f1091::fs) (image x.base xs438) _ _ _ _ _ 0x200002ff0 (0xc) lean_farms_439 (address_add (0x200003000) 0xfffffffffffffff0 (0x200002ff0) (show u437 10 = (0x200003000) from sp1091) (rfl)) rfl)
  let xs440 := (StackWrite.word 0x200002ff1 (x.amount)) :: xs439
  have path440 : Run _ _ ⟨u437,441,(f1091::fs),image x.base xs440⟩ := path439.snoc (step_store u437 (f1091::fs) (image x.base xs439) _ _ _ _ _ 0x200002ff1 (x.amount) lean_farms_440 (address_add (0x200003000) 0xfffffffffffffff1 (0x200002ff1) (show u437 10 = (0x200003000) from sp1091) (rfl)) pay)
  let xs441 := (StackWrite.byte 0x200002ff9 ((x.initial.readU8 (x.account 5 + 132)).toUInt64).toUInt8) :: xs440
  have path441 : Run _ _ ⟨u437,442,(f1091::fs),image x.base xs441⟩ := path440.snoc (step_store u437 (f1091::fs) (image x.base xs440) _ _ _ _ _ 0x200002ff9 ((x.initial.readU8 (x.account 5 + 132)).toUInt64) lean_farms_441 (address_add (0x200003000) 0xfffffffffffffff9 (0x200002ff9) (show u437 10 = (0x200003000) from sp1091) (rfl)) rfl)
  have stackOut : (f1091::fs).map Frame.ret = [1092,147] := congrArg (1092 :: ·) stack
  exact ⟨u437,(f1091::fs),⟨_,path441⟩,stackOut,⟨rfl,rfl,rfl,pay,rfl,rfl,rfl,rfl,rfl,rfl,sp1091⟩,residual path441 h⟩
end FarmAudit.Guard.Pay.Invoke
