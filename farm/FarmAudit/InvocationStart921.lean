import FarmAudit.InvocationInput
namespace FarmAudit.Guard.Pay.Invoke
open LeanSVM Spec Spec.Built FarmSafety Parser
set_option maxRecDepth 12000
theorem start921 (x : Tx) (branch : x.route = .at921) (wire : Wire x.initial x.base) (r : Nat → UInt64) (fs : List Frame)
    (stack : fs.map Frame.ret = [147]) (pay : r 3 = x.amount) (farm : r 6 = x.account 0) (sp : r 10=0x200002000)
    (h : Halts lean_farms.insns ⟨r,921,fs,x.base⟩ (.exit 0 after)) : ∃ u gs, (∃ n, Run n ⟨r,921,fs,x.base⟩ ⟨u,442,gs,image x.base (writesEnterTransfer x)⟩) ∧ gs.map Frame.ret = [x.route.ret,147] ∧ RegsEnterTransfer x u ∧ Halts lean_farms.insns ⟨u,442,gs,image x.base (writesEnterTransfer x)⟩ (.exit 0 after) := by
  rcases x with ⟨initial,base,amount,k⟩
  cases branch
  let x : Tx := ⟨initial,base,amount,.at921⟩
  have beginRun := Run.zero (Mach.mk r 921 fs x.base)
  let u921 := set r 0 (0x200002000)
  have path921 : Run _ _ ⟨u921,922,fs,image x.base []⟩ := beginRun.snoc (step_mov r fs (image x.base []) _ _ _ _ lean_farms_921 sp)
  let u922 := set u921 0 (0x200001ef8)
  have path922 : Run _ _ ⟨u922,923,fs,image x.base []⟩ := path921.snoc (addImm 922 0 0xfffffffffffffef8 (0x200001ef8) u921 fs (image x.base []) lean_farms_922 (address_add (0x200002000) 0xfffffffffffffef8 (0x200001ef8) (show u921 0 = (0x200002000) from rfl) (rfl)))
  let xs923 := (StackWrite.word 0x200001e88 (0x200001ef8)) :: []
  have path923 : Run _ _ ⟨u922,924,fs,image x.base xs923⟩ := path922.snoc (step_store u922 fs (image x.base []) _ _ _ _ _ 0x200001e88 (0x200001ef8) lean_farms_923 (address_add (0x200002000) 0xfffffffffffffe88 (0x200001e88) (show u922 10 = (0x200002000) from sp) (rfl)) rfl)
  let u924 := set u922 0 (x.account 4)
  have path924 : Run _ _ ⟨u924,925,fs,image x.base xs923⟩ := path923.snoc (step_load u922 fs (image x.base xs923) _ _ _ _ _ (0x200001ec8) (x.account 4) lean_farms_924 (address_add (0x200002000) 0xfffffffffffffec8 (0x200001ec8) (show u922 10 = (0x200002000) from sp) (rfl)) ((image_word x.base 0x200001ec8 xs923 (v := x.base.readU64 0x200001ec8) rfl).trans (wire .vault)))
  let xs925 := (StackWrite.word 0x200001ef8 (x.account 4)) :: xs923
  have path925 : Run _ _ ⟨u924,926,fs,image x.base xs925⟩ := path924.snoc (step_store u924 fs (image x.base xs923) _ _ _ _ _ 0x200001ef8 (x.account 4) lean_farms_925 (address_add (0x200002000) 0xfffffffffffffef8 (0x200001ef8) (show u924 10 = (0x200002000) from sp) (rfl)) rfl)
  let u926 := set u924 0 (x.account 5)
  have path926 : Run _ _ ⟨u926,927,fs,image x.base xs925⟩ := path925.snoc (step_load u924 fs (image x.base xs925) _ _ _ _ _ (0x200001eb8) (x.account 5) lean_farms_926 (address_add (0x200002000) 0xfffffffffffffeb8 (0x200001eb8) (show u924 10 = (0x200002000) from sp) (rfl)) ((image_word x.base 0x200001eb8 xs925 (v := x.base.readU64 0x200001eb8) rfl).trans (wire .mint)))
  let xs927 := (StackWrite.word 0x200001f00 (x.account 5)) :: xs925
  have path927 : Run _ _ ⟨u926,928,fs,image x.base xs927⟩ := path926.snoc (step_store u926 fs (image x.base xs925) _ _ _ _ _ 0x200001f00 (x.account 5) lean_farms_927 (address_add (0x200002000) 0xffffffffffffff00 (0x200001f00) (show u926 10 = (0x200002000) from sp) (rfl)) rfl)
  let u928 := set u926 0 (x.account 3)
  have path928 : Run _ _ ⟨u928,929,fs,image x.base xs927⟩ := path927.snoc (step_load u926 fs (image x.base xs927) _ _ _ _ _ (0x200001ee8) (x.account 3) lean_farms_928 (address_add (0x200002000) 0xfffffffffffffee8 (0x200001ee8) (show u926 10 = (0x200002000) from sp) (rfl)) ((image_word x.base 0x200001ee8 xs927 (v := x.base.readU64 0x200001ee8) rfl).trans (wire .dest)))
  let xs929 := (StackWrite.word 0x200001f08 (x.account 3)) :: xs927
  have path929 : Run _ _ ⟨u928,930,fs,image x.base xs929⟩ := path928.snoc (step_store u928 fs (image x.base xs927) _ _ _ _ _ 0x200001f08 (x.account 3) lean_farms_929 (address_add (0x200002000) 0xffffffffffffff08 (0x200001f08) (show u928 10 = (0x200002000) from sp) (rfl)) rfl)
  let u930 := set u928 0 (x.account 6)
  have path930 : Run _ _ ⟨u930,931,fs,image x.base xs929⟩ := path929.snoc (step_load u928 fs (image x.base xs929) _ _ _ _ _ (0x200001ee0) (x.account 6) lean_farms_930 (address_add (0x200002000) 0xfffffffffffffee0 (0x200001ee0) (show u928 10 = (0x200002000) from sp) (rfl)) ((image_word x.base 0x200001ee0 xs929 (v := x.base.readU64 0x200001ee0) rfl).trans (wire .auth)))
  let xs931 := (StackWrite.word 0x200001f10 (x.account 6)) :: xs929
  have path931 : Run _ _ ⟨u930,932,fs,image x.base xs931⟩ := path930.snoc (step_store u930 fs (image x.base xs929) _ _ _ _ _ 0x200001f10 (x.account 6) lean_farms_931 (address_add (0x200002000) 0xffffffffffffff10 (0x200001f10) (show u930 10 = (0x200002000) from sp) (rfl)) rfl)
  let u932 := set u930 1 (0x200002000)
  have path932 : Run _ _ ⟨u932,933,fs,image x.base xs931⟩ := path931.snoc (step_mov u930 fs (image x.base xs931) _ _ _ _ lean_farms_932 sp)
  let u933 := set u932 1 (0x200001f18)
  have path933 : Run _ _ ⟨u933,934,fs,image x.base xs931⟩ := path932.snoc (addImm 933 1 0xffffffffffffff18 (0x200001f18) u932 fs (image x.base xs931) lean_farms_933 (address_add (0x200002000) 0xffffffffffffff18 (0x200001f18) (show u932 1 = (0x200002000) from rfl) (rfl)))
  let xs934 := (StackWrite.four 0x200001f18 (0x6d726166).toUInt32) :: xs931
  have path934 : Run _ _ ⟨u933,935,fs,image x.base xs934⟩ := path933.snoc (step_store u933 fs (image x.base xs931) _ _ _ _ _ 0x200001f18 (0x6d726166) lean_farms_934 (address_add (0x200002000) 0xffffffffffffff18 (0x200001f18) (show u933 10 = (0x200002000) from sp) (rfl)) rfl)
  let u935 := set u933 4 (0x200002000)
  have path935 : Run _ _ ⟨u935,936,fs,image x.base xs934⟩ := path934.snoc (step_mov u933 fs (image x.base xs934) _ _ _ _ lean_farms_935 sp)
  let u936 := set u935 4 (0x200001f1c)
  have path936 : Run _ _ ⟨u936,937,fs,image x.base xs934⟩ := path935.snoc (addImm 936 4 0xffffffffffffff1c (0x200001f1c) u935 fs (image x.base xs934) lean_farms_936 (address_add (0x200002000) 0xffffffffffffff1c (0x200001f1c) (show u935 4 = (0x200002000) from rfl) (rfl)))
  let u937 := set u936 0 ((x.initial.readU8 (x.account 0 + 96)).toUInt64)
  have path937 : Run _ _ ⟨u937,938,fs,image x.base xs934⟩ := path936.snoc (step_load u936 fs (image x.base xs934) _ _ _ _ _ (0x200001ef0) ((x.initial.readU8 (x.account 0 + 96)).toUInt64) lean_farms_937 (address_add (0x200002000) 0xfffffffffffffef0 (0x200001ef0) (show u936 10 = (0x200002000) from sp) (rfl)) ((image_word x.base 0x200001ef0 xs934 (v := x.base.readU64 0x200001ef0) rfl).trans (wire .bump)))
  let xs938 := (StackWrite.byte 0x200001f1c ((x.initial.readU8 (x.account 0 + 96)).toUInt64).toUInt8) :: xs934
  have path938 : Run _ _ ⟨u937,939,fs,image x.base xs938⟩ := path937.snoc (step_store u937 fs (image x.base xs934) _ _ _ _ _ 0x200001f1c ((x.initial.readU8 (x.account 0 + 96)).toUInt64) lean_farms_938 (address_add (0x200002000) 0xffffffffffffff1c (0x200001f1c) (show u937 10 = (0x200002000) from sp) (rfl)) rfl)
  let u939 := set u937 2 (0x200002000)
  have path939 : Run _ _ ⟨u939,940,fs,image x.base xs938⟩ := path938.snoc (step_mov u937 fs (image x.base xs938) _ _ _ _ lean_farms_939 sp)
  let u940 := set u939 2 (0x200001f20)
  have path940 : Run _ _ ⟨u940,941,fs,image x.base xs938⟩ := path939.snoc (addImm 940 2 0xffffffffffffff20 (0x200001f20) u939 fs (image x.base xs938) lean_farms_940 (address_add (0x200002000) 0xffffffffffffff20 (0x200001f20) (show u939 2 = (0x200002000) from rfl) (rfl)))
  let xs941 := (StackWrite.word 0x200001f20 (0x200001f18)) :: xs938
  have path941 : Run _ _ ⟨u940,942,fs,image x.base xs941⟩ := path940.snoc (step_store u940 fs (image x.base xs938) _ _ _ _ _ 0x200001f20 (0x200001f18) lean_farms_941 (address_add (0x200002000) 0xffffffffffffff20 (0x200001f20) (show u940 10 = (0x200002000) from sp) (rfl)) rfl)
  let xs942 := (StackWrite.word 0x200001f28 (0x4)) :: xs941
  have path942 : Run _ _ ⟨u940,943,fs,image x.base xs942⟩ := path941.snoc (step_store u940 fs (image x.base xs941) _ _ _ _ _ 0x200001f28 (0x4) lean_farms_942 (address_add (0x200002000) 0xffffffffffffff28 (0x200001f28) (show u940 10 = (0x200002000) from sp) (rfl)) rfl)
  let u943 := set u940 1 (x.account 0)
  have path943 : Run _ _ ⟨u943,944,fs,image x.base xs942⟩ := path942.snoc (step_mov u940 fs (image x.base xs942) _ _ _ _ lean_farms_943 farm)
  let u944 := set u943 1 (x.account 0 + 8)
  have path944 : Run _ _ ⟨u944,945,fs,image x.base xs942⟩ := path943.snoc (addImm 944 1 0x8 (x.account 0 + 8) u943 fs (image x.base xs942) lean_farms_944 (address_add (x.account 0) 0x8 (x.account 0 + 8) (show u943 1 = (x.account 0) from rfl) (rfl)))
  let xs945 := (StackWrite.word 0x200001f30 (x.account 0 + 8)) :: xs942
  have path945 : Run _ _ ⟨u944,946,fs,image x.base xs945⟩ := path944.snoc (step_store u944 fs (image x.base xs942) _ _ _ _ _ 0x200001f30 (x.account 0 + 8) lean_farms_945 (address_add (0x200002000) 0xffffffffffffff30 (0x200001f30) (show u944 10 = (0x200002000) from sp) (rfl)) rfl)
  let xs946 := (StackWrite.word 0x200001f38 (0x20)) :: xs945
  have path946 : Run _ _ ⟨u944,947,fs,image x.base xs946⟩ := path945.snoc (step_store u944 fs (image x.base xs945) _ _ _ _ _ 0x200001f38 (0x20) lean_farms_946 (address_add (0x200002000) 0xffffffffffffff38 (0x200001f38) (show u944 10 = (0x200002000) from sp) (rfl)) rfl)
  let xs947 := (StackWrite.word 0x200001f40 (0x200001f1c)) :: xs946
  have path947 : Run _ _ ⟨u944,948,fs,image x.base xs947⟩ := path946.snoc (step_store u944 fs (image x.base xs946) _ _ _ _ _ 0x200001f40 (0x200001f1c) lean_farms_947 (address_add (0x200002000) 0xffffffffffffff40 (0x200001f40) (show u944 10 = (0x200002000) from sp) (rfl)) rfl)
  let xs948 := (StackWrite.word 0x200001f48 (0x1)) :: xs947
  have path948 : Run _ _ ⟨u944,949,fs,image x.base xs948⟩ := path947.snoc (step_store u944 fs (image x.base xs947) _ _ _ _ _ 0x200001f48 (0x1) lean_farms_948 (address_add (0x200002000) 0xffffffffffffff48 (0x200001f48) (show u944 10 = (0x200002000) from sp) (rfl)) rfl)
  let u949 := set u944 1 (0x200002000)
  have path949 : Run _ _ ⟨u949,950,fs,image x.base xs948⟩ := path948.snoc (step_mov u944 fs (image x.base xs948) _ _ _ _ lean_farms_949 sp)
  let u950 := set u949 1 (0x200001f50)
  have path950 : Run _ _ ⟨u950,951,fs,image x.base xs948⟩ := path949.snoc (addImm 950 1 0xffffffffffffff50 (0x200001f50) u949 fs (image x.base xs948) lean_farms_950 (address_add (0x200002000) 0xffffffffffffff50 (0x200001f50) (show u949 1 = (0x200002000) from rfl) (rfl)))
  let xs951 := (StackWrite.word 0x200001f50 (0x200001f20)) :: xs948
  have path951 : Run _ _ ⟨u950,952,fs,image x.base xs951⟩ := path950.snoc (step_store u950 fs (image x.base xs948) _ _ _ _ _ 0x200001f50 (0x200001f20) lean_farms_951 (address_add (0x200002000) 0xffffffffffffff50 (0x200001f50) (show u950 10 = (0x200002000) from sp) (rfl)) rfl)
  let xs952 := (StackWrite.word 0x200001f58 (0x3)) :: xs951
  have path952 : Run _ _ ⟨u950,953,fs,image x.base xs952⟩ := path951.snoc (step_store u950 fs (image x.base xs951) _ _ _ _ _ 0x200001f58 (0x3) lean_farms_952 (address_add (0x200002000) 0xffffffffffffff58 (0x200001f58) (show u950 10 = (0x200002000) from sp) (rfl)) rfl)
  let u953 := set u950 2 (0x200001ef8)
  have path953 : Run _ _ ⟨u953,954,fs,image x.base xs952⟩ := path952.snoc (step_load u950 fs (image x.base xs952) _ _ _ _ _ (0x200001e88) (0x200001ef8) lean_farms_953 (address_add (0x200002000) 0xfffffffffffffe88 (0x200001e88) (show u950 10 = (0x200002000) from sp) (rfl)) (image_word x.base 0x200001e88 xs952 (v := (0x200001ef8)) rfl))
  let u954 := set u953 4 ((x.initial.readU8 (x.account 5 + 132)).toUInt64)
  have path954 : Run _ _ ⟨u954,955,fs,image x.base xs952⟩ := path953.snoc (step_load u953 fs (image x.base xs952) _ _ _ _ _ (0x200001ed0) ((x.initial.readU8 (x.account 5 + 132)).toUInt64) lean_farms_954 (address_add (0x200002000) 0xfffffffffffffed0 (0x200001ed0) (show u953 10 = (0x200002000) from sp) (rfl)) ((image_word x.base 0x200001ed0 xs952 (v := x.base.readU64 0x200001ed0) rfl).trans (wire .decimals)))
  let u955 := set u954 5 (0x200001f50)
  have path955 : Run _ _ ⟨u955,956,fs,image x.base xs952⟩ := path954.snoc (step_mov u954 fs (image x.base xs952) _ _ _ _ lean_farms_955 rfl)
  let u956 := set u955 1 (x.account 7)
  have path956 : Run _ _ ⟨u956,957,fs,image x.base xs952⟩ := path955.snoc (step_load u955 fs (image x.base xs952) _ _ _ _ _ (0x200001ed8) (x.account 7) lean_farms_956 (address_add (0x200002000) 0xfffffffffffffed8 (0x200001ed8) (show u955 10 = (0x200002000) from sp) (rfl)) ((image_word x.base 0x200001ed8 xs952 (v := x.base.readU64 0x200001ed8) rfl).trans (wire .token)))
  have room957 : fs.length + 1 < 64 := by
    have depth := congrArg List.length stack
    simp at depth
    omega
  let f957 := callerFrame u956 958
  let entered957 := set u956 10 (u956 10 + 4096)
  have sp957 : entered957 10 = (0x200003000) := address_add (0x200002000) 4096 (0x200003000) (show u956 10 = (0x200002000) from sp) rfl
  have path957 : Run _ _ ⟨entered957,421,(f957::fs),image x.base xs952⟩ := path956.snoc (pushCall 957 421 u956 fs (image x.base xs952) lean_farms_957 room957)
  let xs421 := (StackWrite.word 0x200002ea0 (x.account 7)) :: xs952
  have path421 : Run _ _ ⟨entered957,422,(f957::fs),image x.base xs421⟩ := path957.snoc (step_store entered957 (f957::fs) (image x.base xs952) _ _ _ _ _ 0x200002ea0 (x.account 7) lean_farms_421 (address_add (0x200003000) 0xfffffffffffffea0 (0x200002ea0) (show entered957 10 = (0x200003000) from sp957) (rfl)) rfl)
  let u422 := set entered957 7 (0x200001f50)
  have path422 : Run _ _ ⟨u422,423,(f957::fs),image x.base xs421⟩ := path421.snoc (step_mov entered957 (f957::fs) (image x.base xs421) _ _ _ _ lean_farms_422 rfl)
  let u423 := set u422 1 (x.account 4)
  have path423 : Run _ _ ⟨u423,424,(f957::fs),image x.base xs421⟩ := path422.snoc (step_load u422 (f957::fs) (image x.base xs421) _ _ _ _ _ (0x200001ef8) (x.account 4) lean_farms_423 (address_add (0x200001ef8) 0x0 (0x200001ef8) (show u422 2 = (0x200001ef8) from rfl) (UInt64.add_zero _)) (image_word x.base 0x200001ef8 xs421 (v := (x.account 4)) rfl))
  let u424 := set u423 8 (x.account 5)
  have path424 : Run _ _ ⟨u424,425,(f957::fs),image x.base xs421⟩ := path423.snoc (step_load u423 (f957::fs) (image x.base xs421) _ _ _ _ _ (0x200001f00) (x.account 5) lean_farms_424 (address_add (0x200001ef8) 0x8 (0x200001f00) (show u423 2 = (0x200001ef8) from rfl) (rfl)) (image_word x.base 0x200001f00 xs421 (v := (x.account 5)) rfl))
  let u425 := set u424 9 (x.account 3)
  have path425 : Run _ _ ⟨u425,426,(f957::fs),image x.base xs421⟩ := path424.snoc (step_load u424 (f957::fs) (image x.base xs421) _ _ _ _ _ (0x200001f08) (x.account 3) lean_farms_425 (address_add (0x200001ef8) 0x10 (0x200001f08) (show u424 2 = (0x200001ef8) from rfl) (rfl)) (image_word x.base 0x200001f08 xs421 (v := (x.account 3)) rfl))
  let u426 := set u425 6 (x.account 6)
  have path426 : Run _ _ ⟨u426,427,(f957::fs),image x.base xs421⟩ := path425.snoc (step_load u425 (f957::fs) (image x.base xs421) _ _ _ _ _ (0x200001f10) (x.account 6) lean_farms_426 (address_add (0x200001ef8) 0x18 (0x200001f10) (show u425 2 = (0x200001ef8) from rfl) (rfl)) (image_word x.base 0x200001f10 xs421 (v := (x.account 6)) rfl))
  let u427 := set u426 0 (0x200003000)
  have path427 : Run _ _ ⟨u427,428,(f957::fs),image x.base xs421⟩ := path426.snoc (step_mov u426 (f957::fs) (image x.base xs421) _ _ _ _ lean_farms_427 sp957)
  let u428 := set u427 0 (0x200002ea8)
  have path428 : Run _ _ ⟨u428,429,(f957::fs),image x.base xs421⟩ := path427.snoc (addImm 428 0 0xfffffffffffffea8 (0x200002ea8) u427 (f957::fs) (image x.base xs421) lean_farms_428 (address_add (0x200003000) 0xfffffffffffffea8 (0x200002ea8) (show u427 0 = (0x200003000) from rfl) (rfl)))
  let xs429 := (StackWrite.word 0x200002e98 (0x200002ea8)) :: xs421
  have path429 : Run _ _ ⟨u428,430,(f957::fs),image x.base xs429⟩ := path428.snoc (step_store u428 (f957::fs) (image x.base xs421) _ _ _ _ _ 0x200002e98 (0x200002ea8) lean_farms_429 (address_add (0x200003000) 0xfffffffffffffe98 (0x200002e98) (show u428 10 = (0x200003000) from sp957) (rfl)) rfl)
  let u430 := set u428 0 (0x200003000)
  have path430 : Run _ _ ⟨u430,431,(f957::fs),image x.base xs429⟩ := path429.snoc (step_mov u428 (f957::fs) (image x.base xs429) _ _ _ _ lean_farms_430 sp957)
  let u431 := set u430 0 (0x200002ed0)
  have path431 : Run _ _ ⟨u431,432,(f957::fs),image x.base xs429⟩ := path430.snoc (addImm 431 0 0xfffffffffffffed0 (0x200002ed0) u430 (f957::fs) (image x.base xs429) lean_farms_431 (address_add (0x200003000) 0xfffffffffffffed0 (0x200002ed0) (show u430 0 = (0x200003000) from rfl) (rfl)))
  let xs432 := (StackWrite.word 0x200002e90 (0x200002ed0)) :: xs429
  have path432 : Run _ _ ⟨u431,433,(f957::fs),image x.base xs432⟩ := path431.snoc (step_store u431 (f957::fs) (image x.base xs429) _ _ _ _ _ 0x200002e90 (0x200002ed0) lean_farms_432 (address_add (0x200003000) 0xfffffffffffffe90 (0x200002e90) (show u431 10 = (0x200003000) from sp957) (rfl)) rfl)
  let u433 := set u431 0 (0x200003000)
  have path433 : Run _ _ ⟨u433,434,(f957::fs),image x.base xs432⟩ := path432.snoc (step_mov u431 (f957::fs) (image x.base xs432) _ _ _ _ lean_farms_433 sp957)
  let u434 := set u433 0 (0x200002f10)
  have path434 : Run _ _ ⟨u434,435,(f957::fs),image x.base xs432⟩ := path433.snoc (addImm 434 0 0xffffffffffffff10 (0x200002f10) u433 (f957::fs) (image x.base xs432) lean_farms_434 (address_add (0x200003000) 0xffffffffffffff10 (0x200002f10) (show u433 0 = (0x200003000) from rfl) (rfl)))
  let xs435 := (StackWrite.word 0x200002e88 (0x200002f10)) :: xs432
  have path435 : Run _ _ ⟨u434,436,(f957::fs),image x.base xs435⟩ := path434.snoc (step_store u434 (f957::fs) (image x.base xs432) _ _ _ _ _ 0x200002e88 (0x200002f10) lean_farms_435 (address_add (0x200003000) 0xfffffffffffffe88 (0x200002e88) (show u434 10 = (0x200003000) from sp957) (rfl)) rfl)
  let u436 := set u434 0 (0x200003000)
  have path436 : Run _ _ ⟨u436,437,(f957::fs),image x.base xs435⟩ := path435.snoc (step_mov u434 (f957::fs) (image x.base xs435) _ _ _ _ lean_farms_436 sp957)
  let u437 := set u436 0 (0x200002ff0)
  have path437 : Run _ _ ⟨u437,438,(f957::fs),image x.base xs435⟩ := path436.snoc (addImm 437 0 0xfffffffffffffff0 (0x200002ff0) u436 (f957::fs) (image x.base xs435) lean_farms_437 (address_add (0x200003000) 0xfffffffffffffff0 (0x200002ff0) (show u436 0 = (0x200003000) from rfl) (rfl)))
  let xs438 := (StackWrite.word 0x200002e80 (0x200002ff0)) :: xs435
  have path438 : Run _ _ ⟨u437,439,(f957::fs),image x.base xs438⟩ := path437.snoc (step_store u437 (f957::fs) (image x.base xs435) _ _ _ _ _ 0x200002e80 (0x200002ff0) lean_farms_438 (address_add (0x200003000) 0xfffffffffffffe80 (0x200002e80) (show u437 10 = (0x200003000) from sp957) (rfl)) rfl)
  let xs439 := (StackWrite.byte 0x200002ff0 (0xc).toUInt8) :: xs438
  have path439 : Run _ _ ⟨u437,440,(f957::fs),image x.base xs439⟩ := path438.snoc (step_store u437 (f957::fs) (image x.base xs438) _ _ _ _ _ 0x200002ff0 (0xc) lean_farms_439 (address_add (0x200003000) 0xfffffffffffffff0 (0x200002ff0) (show u437 10 = (0x200003000) from sp957) (rfl)) rfl)
  let xs440 := (StackWrite.word 0x200002ff1 (x.amount)) :: xs439
  have path440 : Run _ _ ⟨u437,441,(f957::fs),image x.base xs440⟩ := path439.snoc (step_store u437 (f957::fs) (image x.base xs439) _ _ _ _ _ 0x200002ff1 (x.amount) lean_farms_440 (address_add (0x200003000) 0xfffffffffffffff1 (0x200002ff1) (show u437 10 = (0x200003000) from sp957) (rfl)) pay)
  let xs441 := (StackWrite.byte 0x200002ff9 ((x.initial.readU8 (x.account 5 + 132)).toUInt64).toUInt8) :: xs440
  have path441 : Run _ _ ⟨u437,442,(f957::fs),image x.base xs441⟩ := path440.snoc (step_store u437 (f957::fs) (image x.base xs440) _ _ _ _ _ 0x200002ff9 ((x.initial.readU8 (x.account 5 + 132)).toUInt64) lean_farms_441 (address_add (0x200003000) 0xfffffffffffffff9 (0x200002ff9) (show u437 10 = (0x200003000) from sp957) (rfl)) rfl)
  have stackOut : (f957::fs).map Frame.ret = [958,147] := congrArg (958 :: ·) stack
  exact ⟨u437,(f957::fs),⟨_,path441⟩,stackOut,⟨rfl,rfl,rfl,pay,rfl,rfl,rfl,rfl,rfl,rfl,sp957⟩,residual path441 h⟩
end FarmAudit.Guard.Pay.Invoke
