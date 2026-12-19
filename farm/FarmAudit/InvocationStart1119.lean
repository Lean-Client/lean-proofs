import FarmAudit.InvocationInput
namespace FarmAudit.Guard.Pay.Invoke
open LeanSVM Spec Spec.Built FarmSafety Parser
set_option maxRecDepth 12000
theorem start1119 (x : Tx) (branch : x.route = .at1119) (wire : Wire x.initial x.base) (r : Nat → UInt64) (fs : List Frame)
    (stack : fs.map Frame.ret = [147]) (pay : r 3 = x.amount) (farm : r 6 = x.account 0) (sp : r 10=0x200002000)
    (h : Halts lean_farms.insns ⟨r,1119,fs,x.base⟩ (.exit 0 after)) : ∃ u gs, (∃ n, Run n ⟨r,1119,fs,x.base⟩ ⟨u,442,gs,image x.base (writesEnterTransfer x)⟩) ∧ gs.map Frame.ret = [x.route.ret,147] ∧ RegsEnterTransfer x u ∧ Halts lean_farms.insns ⟨u,442,gs,image x.base (writesEnterTransfer x)⟩ (.exit 0 after) := by
  rcases x with ⟨initial,base,amount,k⟩
  cases branch
  let x : Tx := ⟨initial,base,amount,.at1119⟩
  have beginRun := Run.zero (Mach.mk r 1119 fs x.base)
  let u1119 := set r 2 (0x200002000)
  have path1119 : Run _ _ ⟨u1119,1120,fs,image x.base []⟩ := beginRun.snoc (step_mov r fs (image x.base []) _ _ _ _ lean_farms_1119 sp)
  let u1120 := set u1119 2 (0x200001f68)
  have path1120 : Run _ _ ⟨u1120,1121,fs,image x.base []⟩ := path1119.snoc (addImm 1120 2 0xffffffffffffff68 (0x200001f68) u1119 fs (image x.base []) lean_farms_1120 (address_add (0x200002000) 0xffffffffffffff68 (0x200001f68) (show u1119 2 = (0x200002000) from rfl) (rfl)))
  let u1121 := set u1120 0 (x.account 4)
  have path1121 : Run _ _ ⟨u1121,1122,fs,image x.base []⟩ := path1120.snoc (step_load u1120 fs (image x.base []) _ _ _ _ _ (0x200001ec8) (x.account 4) lean_farms_1121 (address_add (0x200002000) 0xfffffffffffffec8 (0x200001ec8) (show u1120 10 = (0x200002000) from sp) (rfl)) ((image_word x.base 0x200001ec8 [] (v := x.base.readU64 0x200001ec8) rfl).trans (wire .vault)))
  let xs1122 := (StackWrite.word 0x200001f68 (x.account 4)) :: []
  have path1122 : Run _ _ ⟨u1121,1123,fs,image x.base xs1122⟩ := path1121.snoc (step_store u1121 fs (image x.base []) _ _ _ _ _ 0x200001f68 (x.account 4) lean_farms_1122 (address_add (0x200002000) 0xffffffffffffff68 (0x200001f68) (show u1121 10 = (0x200002000) from sp) (rfl)) rfl)
  let u1123 := set u1121 0 (x.account 5)
  have path1123 : Run _ _ ⟨u1123,1124,fs,image x.base xs1122⟩ := path1122.snoc (step_load u1121 fs (image x.base xs1122) _ _ _ _ _ (0x200001eb8) (x.account 5) lean_farms_1123 (address_add (0x200002000) 0xfffffffffffffeb8 (0x200001eb8) (show u1121 10 = (0x200002000) from sp) (rfl)) ((image_word x.base 0x200001eb8 xs1122 (v := x.base.readU64 0x200001eb8) rfl).trans (wire .mint)))
  let xs1124 := (StackWrite.word 0x200001f70 (x.account 5)) :: xs1122
  have path1124 : Run _ _ ⟨u1123,1125,fs,image x.base xs1124⟩ := path1123.snoc (step_store u1123 fs (image x.base xs1122) _ _ _ _ _ 0x200001f70 (x.account 5) lean_farms_1124 (address_add (0x200002000) 0xffffffffffffff70 (0x200001f70) (show u1123 10 = (0x200002000) from sp) (rfl)) rfl)
  let u1125 := set u1123 0 (x.account 3)
  have path1125 : Run _ _ ⟨u1125,1126,fs,image x.base xs1124⟩ := path1124.snoc (step_load u1123 fs (image x.base xs1124) _ _ _ _ _ (0x200001ee8) (x.account 3) lean_farms_1125 (address_add (0x200002000) 0xfffffffffffffee8 (0x200001ee8) (show u1123 10 = (0x200002000) from sp) (rfl)) ((image_word x.base 0x200001ee8 xs1124 (v := x.base.readU64 0x200001ee8) rfl).trans (wire .dest)))
  let xs1126 := (StackWrite.word 0x200001f78 (x.account 3)) :: xs1124
  have path1126 : Run _ _ ⟨u1125,1127,fs,image x.base xs1126⟩ := path1125.snoc (step_store u1125 fs (image x.base xs1124) _ _ _ _ _ 0x200001f78 (x.account 3) lean_farms_1126 (address_add (0x200002000) 0xffffffffffffff78 (0x200001f78) (show u1125 10 = (0x200002000) from sp) (rfl)) rfl)
  let u1127 := set u1125 0 (x.account 6)
  have path1127 : Run _ _ ⟨u1127,1128,fs,image x.base xs1126⟩ := path1126.snoc (step_load u1125 fs (image x.base xs1126) _ _ _ _ _ (0x200001ee0) (x.account 6) lean_farms_1127 (address_add (0x200002000) 0xfffffffffffffee0 (0x200001ee0) (show u1125 10 = (0x200002000) from sp) (rfl)) ((image_word x.base 0x200001ee0 xs1126 (v := x.base.readU64 0x200001ee0) rfl).trans (wire .auth)))
  let xs1128 := (StackWrite.word 0x200001f80 (x.account 6)) :: xs1126
  have path1128 : Run _ _ ⟨u1127,1129,fs,image x.base xs1128⟩ := path1127.snoc (step_store u1127 fs (image x.base xs1126) _ _ _ _ _ 0x200001f80 (x.account 6) lean_farms_1128 (address_add (0x200002000) 0xffffffffffffff80 (0x200001f80) (show u1127 10 = (0x200002000) from sp) (rfl)) rfl)
  let u1129 := set u1127 1 (0x200002000)
  have path1129 : Run _ _ ⟨u1129,1130,fs,image x.base xs1128⟩ := path1128.snoc (step_mov u1127 fs (image x.base xs1128) _ _ _ _ lean_farms_1129 sp)
  let u1130 := set u1129 1 (0x200001f88)
  have path1130 : Run _ _ ⟨u1130,1131,fs,image x.base xs1128⟩ := path1129.snoc (addImm 1130 1 0xffffffffffffff88 (0x200001f88) u1129 fs (image x.base xs1128) lean_farms_1130 (address_add (0x200002000) 0xffffffffffffff88 (0x200001f88) (show u1129 1 = (0x200002000) from rfl) (rfl)))
  let xs1131 := (StackWrite.four 0x200001f88 (0x6d726166).toUInt32) :: xs1128
  have path1131 : Run _ _ ⟨u1130,1132,fs,image x.base xs1131⟩ := path1130.snoc (step_store u1130 fs (image x.base xs1128) _ _ _ _ _ 0x200001f88 (0x6d726166) lean_farms_1131 (address_add (0x200002000) 0xffffffffffffff88 (0x200001f88) (show u1130 10 = (0x200002000) from sp) (rfl)) rfl)
  let u1132 := set u1130 4 (0x200002000)
  have path1132 : Run _ _ ⟨u1132,1133,fs,image x.base xs1131⟩ := path1131.snoc (step_mov u1130 fs (image x.base xs1131) _ _ _ _ lean_farms_1132 sp)
  let u1133 := set u1132 4 (0x200001f8c)
  have path1133 : Run _ _ ⟨u1133,1134,fs,image x.base xs1131⟩ := path1132.snoc (addImm 1133 4 0xffffffffffffff8c (0x200001f8c) u1132 fs (image x.base xs1131) lean_farms_1133 (address_add (0x200002000) 0xffffffffffffff8c (0x200001f8c) (show u1132 4 = (0x200002000) from rfl) (rfl)))
  let u1134 := set u1133 0 ((x.initial.readU8 (x.account 0 + 96)).toUInt64)
  have path1134 : Run _ _ ⟨u1134,1135,fs,image x.base xs1131⟩ := path1133.snoc (step_load u1133 fs (image x.base xs1131) _ _ _ _ _ (0x200001ef0) ((x.initial.readU8 (x.account 0 + 96)).toUInt64) lean_farms_1134 (address_add (0x200002000) 0xfffffffffffffef0 (0x200001ef0) (show u1133 10 = (0x200002000) from sp) (rfl)) ((image_word x.base 0x200001ef0 xs1131 (v := x.base.readU64 0x200001ef0) rfl).trans (wire .bump)))
  let xs1135 := (StackWrite.byte 0x200001f8c ((x.initial.readU8 (x.account 0 + 96)).toUInt64).toUInt8) :: xs1131
  have path1135 : Run _ _ ⟨u1134,1136,fs,image x.base xs1135⟩ := path1134.snoc (step_store u1134 fs (image x.base xs1131) _ _ _ _ _ 0x200001f8c ((x.initial.readU8 (x.account 0 + 96)).toUInt64) lean_farms_1135 (address_add (0x200002000) 0xffffffffffffff8c (0x200001f8c) (show u1134 10 = (0x200002000) from sp) (rfl)) rfl)
  let u1136 := set u1134 7 (0x200002000)
  have path1136 : Run _ _ ⟨u1136,1137,fs,image x.base xs1135⟩ := path1135.snoc (step_mov u1134 fs (image x.base xs1135) _ _ _ _ lean_farms_1136 sp)
  let u1137 := set u1136 7 (0x200001f90)
  have path1137 : Run _ _ ⟨u1137,1138,fs,image x.base xs1135⟩ := path1136.snoc (addImm 1137 7 0xffffffffffffff90 (0x200001f90) u1136 fs (image x.base xs1135) lean_farms_1137 (address_add (0x200002000) 0xffffffffffffff90 (0x200001f90) (show u1136 7 = (0x200002000) from rfl) (rfl)))
  let xs1138 := (StackWrite.word 0x200001f90 (0x200001f88)) :: xs1135
  have path1138 : Run _ _ ⟨u1137,1139,fs,image x.base xs1138⟩ := path1137.snoc (step_store u1137 fs (image x.base xs1135) _ _ _ _ _ 0x200001f90 (0x200001f88) lean_farms_1138 (address_add (0x200002000) 0xffffffffffffff90 (0x200001f90) (show u1137 10 = (0x200002000) from sp) (rfl)) rfl)
  let xs1139 := (StackWrite.word 0x200001f98 (0x4)) :: xs1138
  have path1139 : Run _ _ ⟨u1137,1140,fs,image x.base xs1139⟩ := path1138.snoc (step_store u1137 fs (image x.base xs1138) _ _ _ _ _ 0x200001f98 (0x4) lean_farms_1139 (address_add (0x200002000) 0xffffffffffffff98 (0x200001f98) (show u1137 10 = (0x200002000) from sp) (rfl)) rfl)
  let u1140 := set u1137 6 (x.account 0 + 8)
  have path1140 : Run _ _ ⟨u1140,1141,fs,image x.base xs1139⟩ := path1139.snoc (addImm 1140 6 0x8 (x.account 0 + 8) u1137 fs (image x.base xs1139) lean_farms_1140 (address_add (x.account 0) 0x8 (x.account 0 + 8) (show u1137 6 = (x.account 0) from farm) (rfl)))
  let xs1141 := (StackWrite.word 0x200001fa0 (x.account 0 + 8)) :: xs1139
  have path1141 : Run _ _ ⟨u1140,1142,fs,image x.base xs1141⟩ := path1140.snoc (step_store u1140 fs (image x.base xs1139) _ _ _ _ _ 0x200001fa0 (x.account 0 + 8) lean_farms_1141 (address_add (0x200002000) 0xffffffffffffffa0 (0x200001fa0) (show u1140 10 = (0x200002000) from sp) (rfl)) rfl)
  let xs1142 := (StackWrite.word 0x200001fa8 (0x20)) :: xs1141
  have path1142 : Run _ _ ⟨u1140,1143,fs,image x.base xs1142⟩ := path1141.snoc (step_store u1140 fs (image x.base xs1141) _ _ _ _ _ 0x200001fa8 (0x20) lean_farms_1142 (address_add (0x200002000) 0xffffffffffffffa8 (0x200001fa8) (show u1140 10 = (0x200002000) from sp) (rfl)) rfl)
  let xs1143 := (StackWrite.word 0x200001fb0 (0x200001f8c)) :: xs1142
  have path1143 : Run _ _ ⟨u1140,1144,fs,image x.base xs1143⟩ := path1142.snoc (step_store u1140 fs (image x.base xs1142) _ _ _ _ _ 0x200001fb0 (0x200001f8c) lean_farms_1143 (address_add (0x200002000) 0xffffffffffffffb0 (0x200001fb0) (show u1140 10 = (0x200002000) from sp) (rfl)) rfl)
  let xs1144 := (StackWrite.word 0x200001fb8 (0x1)) :: xs1143
  have path1144 : Run _ _ ⟨u1140,1145,fs,image x.base xs1144⟩ := path1143.snoc (step_store u1140 fs (image x.base xs1143) _ _ _ _ _ 0x200001fb8 (0x1) lean_farms_1144 (address_add (0x200002000) 0xffffffffffffffb8 (0x200001fb8) (show u1140 10 = (0x200002000) from sp) (rfl)) rfl)
  let u1145 := set u1140 1 (0x200002000)
  have path1145 : Run _ _ ⟨u1145,1146,fs,image x.base xs1144⟩ := path1144.snoc (step_mov u1140 fs (image x.base xs1144) _ _ _ _ lean_farms_1145 sp)
  let u1146 := set u1145 1 (0x200001fc0)
  have path1146 : Run _ _ ⟨u1146,1147,fs,image x.base xs1144⟩ := path1145.snoc (addImm 1146 1 0xffffffffffffffc0 (0x200001fc0) u1145 fs (image x.base xs1144) lean_farms_1146 (address_add (0x200002000) 0xffffffffffffffc0 (0x200001fc0) (show u1145 1 = (0x200002000) from rfl) (rfl)))
  let xs1147 := (StackWrite.word 0x200001fc0 (0x200001f90)) :: xs1144
  have path1147 : Run _ _ ⟨u1146,1148,fs,image x.base xs1147⟩ := path1146.snoc (step_store u1146 fs (image x.base xs1144) _ _ _ _ _ 0x200001fc0 (0x200001f90) lean_farms_1147 (address_add (0x200002000) 0xffffffffffffffc0 (0x200001fc0) (show u1146 10 = (0x200002000) from sp) (rfl)) rfl)
  let xs1148 := (StackWrite.word 0x200001fc8 (0x3)) :: xs1147
  have path1148 : Run _ _ ⟨u1146,1149,fs,image x.base xs1148⟩ := path1147.snoc (step_store u1146 fs (image x.base xs1147) _ _ _ _ _ 0x200001fc8 (0x3) lean_farms_1148 (address_add (0x200002000) 0xffffffffffffffc8 (0x200001fc8) (show u1146 10 = (0x200002000) from sp) (rfl)) rfl)
  let u1149 := set u1146 4 ((x.initial.readU8 (x.account 5 + 132)).toUInt64)
  have path1149 : Run _ _ ⟨u1149,1150,fs,image x.base xs1148⟩ := path1148.snoc (step_load u1146 fs (image x.base xs1148) _ _ _ _ _ (0x200001ed0) ((x.initial.readU8 (x.account 5 + 132)).toUInt64) lean_farms_1149 (address_add (0x200002000) 0xfffffffffffffed0 (0x200001ed0) (show u1146 10 = (0x200002000) from sp) (rfl)) ((image_word x.base 0x200001ed0 xs1148 (v := x.base.readU64 0x200001ed0) rfl).trans (wire .decimals)))
  let u1150 := set u1149 5 (0x200001fc0)
  have path1150 : Run _ _ ⟨u1150,1151,fs,image x.base xs1148⟩ := path1149.snoc (step_mov u1149 fs (image x.base xs1148) _ _ _ _ lean_farms_1150 rfl)
  let u1151 := set u1150 1 (x.account 7)
  have path1151 : Run _ _ ⟨u1151,1152,fs,image x.base xs1148⟩ := path1150.snoc (step_load u1150 fs (image x.base xs1148) _ _ _ _ _ (0x200001ed8) (x.account 7) lean_farms_1151 (address_add (0x200002000) 0xfffffffffffffed8 (0x200001ed8) (show u1150 10 = (0x200002000) from sp) (rfl)) ((image_word x.base 0x200001ed8 xs1148 (v := x.base.readU64 0x200001ed8) rfl).trans (wire .token)))
  have room1152 : fs.length + 1 < 64 := by
    have depth := congrArg List.length stack
    simp at depth
    omega
  let f1152 := callerFrame u1151 1153
  let entered1152 := set u1151 10 (u1151 10 + 4096)
  have sp1152 : entered1152 10 = (0x200003000) := address_add (0x200002000) 4096 (0x200003000) (show u1151 10 = (0x200002000) from sp) rfl
  have path1152 : Run _ _ ⟨entered1152,421,(f1152::fs),image x.base xs1148⟩ := path1151.snoc (pushCall 1152 421 u1151 fs (image x.base xs1148) lean_farms_1152 room1152)
  let xs421 := (StackWrite.word 0x200002ea0 (x.account 7)) :: xs1148
  have path421 : Run _ _ ⟨entered1152,422,(f1152::fs),image x.base xs421⟩ := path1152.snoc (step_store entered1152 (f1152::fs) (image x.base xs1148) _ _ _ _ _ 0x200002ea0 (x.account 7) lean_farms_421 (address_add (0x200003000) 0xfffffffffffffea0 (0x200002ea0) (show entered1152 10 = (0x200003000) from sp1152) (rfl)) rfl)
  let u422 := set entered1152 7 (0x200001fc0)
  have path422 : Run _ _ ⟨u422,423,(f1152::fs),image x.base xs421⟩ := path421.snoc (step_mov entered1152 (f1152::fs) (image x.base xs421) _ _ _ _ lean_farms_422 rfl)
  let u423 := set u422 1 (x.account 4)
  have path423 : Run _ _ ⟨u423,424,(f1152::fs),image x.base xs421⟩ := path422.snoc (step_load u422 (f1152::fs) (image x.base xs421) _ _ _ _ _ (0x200001f68) (x.account 4) lean_farms_423 (address_add (0x200001f68) 0x0 (0x200001f68) (show u422 2 = (0x200001f68) from rfl) (UInt64.add_zero _)) (image_word x.base 0x200001f68 xs421 (v := (x.account 4)) rfl))
  let u424 := set u423 8 (x.account 5)
  have path424 : Run _ _ ⟨u424,425,(f1152::fs),image x.base xs421⟩ := path423.snoc (step_load u423 (f1152::fs) (image x.base xs421) _ _ _ _ _ (0x200001f70) (x.account 5) lean_farms_424 (address_add (0x200001f68) 0x8 (0x200001f70) (show u423 2 = (0x200001f68) from rfl) (rfl)) (image_word x.base 0x200001f70 xs421 (v := (x.account 5)) rfl))
  let u425 := set u424 9 (x.account 3)
  have path425 : Run _ _ ⟨u425,426,(f1152::fs),image x.base xs421⟩ := path424.snoc (step_load u424 (f1152::fs) (image x.base xs421) _ _ _ _ _ (0x200001f78) (x.account 3) lean_farms_425 (address_add (0x200001f68) 0x10 (0x200001f78) (show u424 2 = (0x200001f68) from rfl) (rfl)) (image_word x.base 0x200001f78 xs421 (v := (x.account 3)) rfl))
  let u426 := set u425 6 (x.account 6)
  have path426 : Run _ _ ⟨u426,427,(f1152::fs),image x.base xs421⟩ := path425.snoc (step_load u425 (f1152::fs) (image x.base xs421) _ _ _ _ _ (0x200001f80) (x.account 6) lean_farms_426 (address_add (0x200001f68) 0x18 (0x200001f80) (show u425 2 = (0x200001f68) from rfl) (rfl)) (image_word x.base 0x200001f80 xs421 (v := (x.account 6)) rfl))
  let u427 := set u426 0 (0x200003000)
  have path427 : Run _ _ ⟨u427,428,(f1152::fs),image x.base xs421⟩ := path426.snoc (step_mov u426 (f1152::fs) (image x.base xs421) _ _ _ _ lean_farms_427 sp1152)
  let u428 := set u427 0 (0x200002ea8)
  have path428 : Run _ _ ⟨u428,429,(f1152::fs),image x.base xs421⟩ := path427.snoc (addImm 428 0 0xfffffffffffffea8 (0x200002ea8) u427 (f1152::fs) (image x.base xs421) lean_farms_428 (address_add (0x200003000) 0xfffffffffffffea8 (0x200002ea8) (show u427 0 = (0x200003000) from rfl) (rfl)))
  let xs429 := (StackWrite.word 0x200002e98 (0x200002ea8)) :: xs421
  have path429 : Run _ _ ⟨u428,430,(f1152::fs),image x.base xs429⟩ := path428.snoc (step_store u428 (f1152::fs) (image x.base xs421) _ _ _ _ _ 0x200002e98 (0x200002ea8) lean_farms_429 (address_add (0x200003000) 0xfffffffffffffe98 (0x200002e98) (show u428 10 = (0x200003000) from sp1152) (rfl)) rfl)
  let u430 := set u428 0 (0x200003000)
  have path430 : Run _ _ ⟨u430,431,(f1152::fs),image x.base xs429⟩ := path429.snoc (step_mov u428 (f1152::fs) (image x.base xs429) _ _ _ _ lean_farms_430 sp1152)
  let u431 := set u430 0 (0x200002ed0)
  have path431 : Run _ _ ⟨u431,432,(f1152::fs),image x.base xs429⟩ := path430.snoc (addImm 431 0 0xfffffffffffffed0 (0x200002ed0) u430 (f1152::fs) (image x.base xs429) lean_farms_431 (address_add (0x200003000) 0xfffffffffffffed0 (0x200002ed0) (show u430 0 = (0x200003000) from rfl) (rfl)))
  let xs432 := (StackWrite.word 0x200002e90 (0x200002ed0)) :: xs429
  have path432 : Run _ _ ⟨u431,433,(f1152::fs),image x.base xs432⟩ := path431.snoc (step_store u431 (f1152::fs) (image x.base xs429) _ _ _ _ _ 0x200002e90 (0x200002ed0) lean_farms_432 (address_add (0x200003000) 0xfffffffffffffe90 (0x200002e90) (show u431 10 = (0x200003000) from sp1152) (rfl)) rfl)
  let u433 := set u431 0 (0x200003000)
  have path433 : Run _ _ ⟨u433,434,(f1152::fs),image x.base xs432⟩ := path432.snoc (step_mov u431 (f1152::fs) (image x.base xs432) _ _ _ _ lean_farms_433 sp1152)
  let u434 := set u433 0 (0x200002f10)
  have path434 : Run _ _ ⟨u434,435,(f1152::fs),image x.base xs432⟩ := path433.snoc (addImm 434 0 0xffffffffffffff10 (0x200002f10) u433 (f1152::fs) (image x.base xs432) lean_farms_434 (address_add (0x200003000) 0xffffffffffffff10 (0x200002f10) (show u433 0 = (0x200003000) from rfl) (rfl)))
  let xs435 := (StackWrite.word 0x200002e88 (0x200002f10)) :: xs432
  have path435 : Run _ _ ⟨u434,436,(f1152::fs),image x.base xs435⟩ := path434.snoc (step_store u434 (f1152::fs) (image x.base xs432) _ _ _ _ _ 0x200002e88 (0x200002f10) lean_farms_435 (address_add (0x200003000) 0xfffffffffffffe88 (0x200002e88) (show u434 10 = (0x200003000) from sp1152) (rfl)) rfl)
  let u436 := set u434 0 (0x200003000)
  have path436 : Run _ _ ⟨u436,437,(f1152::fs),image x.base xs435⟩ := path435.snoc (step_mov u434 (f1152::fs) (image x.base xs435) _ _ _ _ lean_farms_436 sp1152)
  let u437 := set u436 0 (0x200002ff0)
  have path437 : Run _ _ ⟨u437,438,(f1152::fs),image x.base xs435⟩ := path436.snoc (addImm 437 0 0xfffffffffffffff0 (0x200002ff0) u436 (f1152::fs) (image x.base xs435) lean_farms_437 (address_add (0x200003000) 0xfffffffffffffff0 (0x200002ff0) (show u436 0 = (0x200003000) from rfl) (rfl)))
  let xs438 := (StackWrite.word 0x200002e80 (0x200002ff0)) :: xs435
  have path438 : Run _ _ ⟨u437,439,(f1152::fs),image x.base xs438⟩ := path437.snoc (step_store u437 (f1152::fs) (image x.base xs435) _ _ _ _ _ 0x200002e80 (0x200002ff0) lean_farms_438 (address_add (0x200003000) 0xfffffffffffffe80 (0x200002e80) (show u437 10 = (0x200003000) from sp1152) (rfl)) rfl)
  let xs439 := (StackWrite.byte 0x200002ff0 (0xc).toUInt8) :: xs438
  have path439 : Run _ _ ⟨u437,440,(f1152::fs),image x.base xs439⟩ := path438.snoc (step_store u437 (f1152::fs) (image x.base xs438) _ _ _ _ _ 0x200002ff0 (0xc) lean_farms_439 (address_add (0x200003000) 0xfffffffffffffff0 (0x200002ff0) (show u437 10 = (0x200003000) from sp1152) (rfl)) rfl)
  let xs440 := (StackWrite.word 0x200002ff1 (x.amount)) :: xs439
  have path440 : Run _ _ ⟨u437,441,(f1152::fs),image x.base xs440⟩ := path439.snoc (step_store u437 (f1152::fs) (image x.base xs439) _ _ _ _ _ 0x200002ff1 (x.amount) lean_farms_440 (address_add (0x200003000) 0xfffffffffffffff1 (0x200002ff1) (show u437 10 = (0x200003000) from sp1152) (rfl)) pay)
  let xs441 := (StackWrite.byte 0x200002ff9 ((x.initial.readU8 (x.account 5 + 132)).toUInt64).toUInt8) :: xs440
  have path441 : Run _ _ ⟨u437,442,(f1152::fs),image x.base xs441⟩ := path440.snoc (step_store u437 (f1152::fs) (image x.base xs440) _ _ _ _ _ 0x200002ff9 ((x.initial.readU8 (x.account 5 + 132)).toUInt64) lean_farms_441 (address_add (0x200003000) 0xfffffffffffffff9 (0x200002ff9) (show u437 10 = (0x200003000) from sp1152) (rfl)) rfl)
  have stackOut : (f1152::fs).map Frame.ret = [1153,147] := congrArg (1153 :: ·) stack
  exact ⟨u437,(f1152::fs),⟨_,path441⟩,stackOut,⟨rfl,rfl,rfl,pay,rfl,rfl,rfl,rfl,rfl,rfl,sp1152⟩,residual path441 h⟩
end FarmAudit.Guard.Pay.Invoke
