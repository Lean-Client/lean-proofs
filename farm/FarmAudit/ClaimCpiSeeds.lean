import FarmAudit.ClaimCpiDecode
namespace FarmAudit.Guard.Pay.Invoke
open LeanSVM Spec Spec.Built FarmSafety

private theorem group_shapeA (e : SvmState) (start : UInt64) (n : Nat)
    (ptr : e.readU64 0x200001f50 = start) (len : e.readU64 0x200001f58 = UInt64.ofNat n)
    (bound : n < 2^64) :
    Kit.decodeSeeds e.mem 0x200001f50 1 = [Kit.decodeSeedGroup e.mem start n] := by
  change [Kit.decodeSeedGroup e.mem (e.readU64 0x200001f50) (e.readU64 0x200001f58).toNat] = _
  rw [ptr,len,UInt64.toNat_ofNat',Nat.mod_eq_of_lt bound]

private theorem three_seedsA (e : SvmState) (farm : UInt64) (bump : UInt8)
    (p0 : e.readU64 0x200001f20 = 0x200001f18) (n0 : e.readU64 0x200001f28 = 4)
    (p1 : e.readU64 0x200001f30 = farm) (n1 : e.readU64 0x200001f38 = 32)
    (p2 : e.readU64 0x200001f40 = 0x200001f1c) (n2 : e.readU64 0x200001f48 = 1)
    (b0 : e.mem 0x200001f18 = 102) (b1 : e.mem 0x200001f19 = 97)
    (b2 : e.mem 0x200001f1a = 114) (b3 : e.mem 0x200001f1b = 109)
    (last : e.mem 0x200001f1c = bump) :
    Kit.decodeSeedGroup e.mem 0x200001f20 3 =
      [Kit.tagBytes LeanFarms.tagAuth,Kit.bytesAt e.mem farm 32,⟨#[bump]⟩] := by
  change [Kit.bytesAt e.mem (e.readU64 0x200001f20) (min (e.readU64 0x200001f28).toNat 33),
    Kit.bytesAt e.mem (e.readU64 0x200001f30) (min (e.readU64 0x200001f38).toNat 33),
    Kit.bytesAt e.mem (e.readU64 0x200001f40) (min (e.readU64 0x200001f48).toNat 33)] = _
  rw [p0,n0,p1,n1,p2,n2]
  change [Kit.bytesAt e.mem 0x200001f18 4,Kit.bytesAt e.mem farm 32,Kit.bytesAt e.mem 0x200001f1c 1] = _
  rw [Kit.bytesAt_four,Kit.bytesAt_one]
  change [ByteArray.mk #[e.mem 0x200001f18,e.mem 0x200001f19,e.mem 0x200001f1a,e.mem 0x200001f1b],_,ByteArray.mk #[e.mem 0x200001f1c]] = _
  rw [b0,b1,b2,b3,last]; rfl

private theorem seeds921 (x : Tx) (branch : x.route = .at921) :
    Kit.decodeSeeds x.cpiState.mem x.invocation.seedsPtr x.invocation.seedsLen.toNat =
      [[Kit.tagBytes LeanFarms.tagAuth,Kit.bytesAt x.cpiState.mem (x.account 0+8) 32,⟨#[x.bump]⟩]] := by
  rcases x with ⟨i,b,a,k⟩
  cases branch
  let x : Tx := ⟨i,b,a,.at921⟩
  have group := group_shapeA x.cpiState 0x200001f20 3
    (image_word x.base 0x200001f50 (writesInvokeFrame x) rfl)
    (image_word x.base 0x200001f58 (writesInvokeFrame x) rfl) (by decide)
  have seeds := three_seedsA x.cpiState (x.account 0+8) x.bump
    (image_word x.base 0x200001f20 (writesInvokeFrame x) rfl) (image_word x.base 0x200001f28 (writesInvokeFrame x) rfl)
    (image_word x.base 0x200001f30 (writesInvokeFrame x) rfl) (image_word x.base 0x200001f38 (writesInvokeFrame x) rfl)
    (image_word x.base 0x200001f40 (writesInvokeFrame x) rfl) (image_word x.base 0x200001f48 (writesInvokeFrame x) rfl)
    (image_byte x.base 0x200001f18 (writesInvokeFrame x) rfl) (image_byte x.base 0x200001f19 (writesInvokeFrame x) rfl)
    (image_byte x.base 0x200001f1a (writesInvokeFrame x) rfl) (image_byte x.base 0x200001f1b (writesInvokeFrame x) rfl)
    ((image_byte x.base 0x200001f1c (writesInvokeFrame x) (v := x.bump.toUInt64.toUInt8) rfl).trans (UInt8.toUInt8_toUInt64 _))
  rw [seeds] at group
  exact group
private theorem seeds994 (x : Tx) (branch : x.route = .at994) :
    Kit.decodeSeeds x.cpiState.mem x.invocation.seedsPtr x.invocation.seedsLen.toNat =
      [[Kit.tagBytes LeanFarms.tagAuth,Kit.bytesAt x.cpiState.mem (x.account 0+8) 32,⟨#[x.bump]⟩]] := by
  rcases x with ⟨i,b,a,k⟩
  cases branch
  let x : Tx := ⟨i,b,a,.at994⟩
  have group := group_shapeA x.cpiState 0x200001f20 3
    (image_word x.base 0x200001f50 (writesInvokeFrame x) rfl)
    (image_word x.base 0x200001f58 (writesInvokeFrame x) rfl) (by decide)
  have seeds := three_seedsA x.cpiState (x.account 0+8) x.bump
    (image_word x.base 0x200001f20 (writesInvokeFrame x) rfl) (image_word x.base 0x200001f28 (writesInvokeFrame x) rfl)
    (image_word x.base 0x200001f30 (writesInvokeFrame x) rfl) (image_word x.base 0x200001f38 (writesInvokeFrame x) rfl)
    (image_word x.base 0x200001f40 (writesInvokeFrame x) rfl) (image_word x.base 0x200001f48 (writesInvokeFrame x) rfl)
    (image_byte x.base 0x200001f18 (writesInvokeFrame x) rfl) (image_byte x.base 0x200001f19 (writesInvokeFrame x) rfl)
    (image_byte x.base 0x200001f1a (writesInvokeFrame x) rfl) (image_byte x.base 0x200001f1b (writesInvokeFrame x) rfl)
    ((image_byte x.base 0x200001f1c (writesInvokeFrame x) (v := x.bump.toUInt64.toUInt8) rfl).trans (UInt8.toUInt8_toUInt64 _))
  rw [seeds] at group
  exact group
private theorem group_shapeB (e : SvmState) (start : UInt64) (n : Nat)
    (ptr : e.readU64 0x200001fc0 = start) (len : e.readU64 0x200001fc8 = UInt64.ofNat n)
    (bound : n < 2^64) :
    Kit.decodeSeeds e.mem 0x200001fc0 1 = [Kit.decodeSeedGroup e.mem start n] := by
  change [Kit.decodeSeedGroup e.mem (e.readU64 0x200001fc0) (e.readU64 0x200001fc8).toNat] = _
  rw [ptr,len,UInt64.toNat_ofNat',Nat.mod_eq_of_lt bound]

private theorem three_seedsB (e : SvmState) (farm : UInt64) (bump : UInt8)
    (p0 : e.readU64 0x200001f90 = 0x200001f88) (n0 : e.readU64 0x200001f98 = 4)
    (p1 : e.readU64 0x200001fa0 = farm) (n1 : e.readU64 0x200001fa8 = 32)
    (p2 : e.readU64 0x200001fb0 = 0x200001f8c) (n2 : e.readU64 0x200001fb8 = 1)
    (b0 : e.mem 0x200001f88 = 102) (b1 : e.mem 0x200001f89 = 97)
    (b2 : e.mem 0x200001f8a = 114) (b3 : e.mem 0x200001f8b = 109)
    (last : e.mem 0x200001f8c = bump) :
    Kit.decodeSeedGroup e.mem 0x200001f90 3 =
      [Kit.tagBytes LeanFarms.tagAuth,Kit.bytesAt e.mem farm 32,⟨#[bump]⟩] := by
  change [Kit.bytesAt e.mem (e.readU64 0x200001f90) (min (e.readU64 0x200001f98).toNat 33),
    Kit.bytesAt e.mem (e.readU64 0x200001fa0) (min (e.readU64 0x200001fa8).toNat 33),
    Kit.bytesAt e.mem (e.readU64 0x200001fb0) (min (e.readU64 0x200001fb8).toNat 33)] = _
  rw [p0,n0,p1,n1,p2,n2]
  change [Kit.bytesAt e.mem 0x200001f88 4,Kit.bytesAt e.mem farm 32,Kit.bytesAt e.mem 0x200001f8c 1] = _
  rw [Kit.bytesAt_four,Kit.bytesAt_one]
  change [ByteArray.mk #[e.mem 0x200001f88,e.mem 0x200001f89,e.mem 0x200001f8a,e.mem 0x200001f8b],_,ByteArray.mk #[e.mem 0x200001f8c]] = _
  rw [b0,b1,b2,b3,last]; rfl

private theorem seeds1055 (x : Tx) (branch : x.route = .at1055) :
    Kit.decodeSeeds x.cpiState.mem x.invocation.seedsPtr x.invocation.seedsLen.toNat =
      [[Kit.tagBytes LeanFarms.tagAuth,Kit.bytesAt x.cpiState.mem (x.account 0+8) 32,⟨#[x.bump]⟩]] := by
  rcases x with ⟨i,b,a,k⟩
  cases branch
  let x : Tx := ⟨i,b,a,.at1055⟩
  have group := group_shapeB x.cpiState 0x200001f90 3
    (image_word x.base 0x200001fc0 (writesInvokeFrame x) rfl)
    (image_word x.base 0x200001fc8 (writesInvokeFrame x) rfl) (by decide)
  have seeds := three_seedsB x.cpiState (x.account 0+8) x.bump
    (image_word x.base 0x200001f90 (writesInvokeFrame x) rfl) (image_word x.base 0x200001f98 (writesInvokeFrame x) rfl)
    (image_word x.base 0x200001fa0 (writesInvokeFrame x) rfl) (image_word x.base 0x200001fa8 (writesInvokeFrame x) rfl)
    (image_word x.base 0x200001fb0 (writesInvokeFrame x) rfl) (image_word x.base 0x200001fb8 (writesInvokeFrame x) rfl)
    (image_byte x.base 0x200001f88 (writesInvokeFrame x) rfl) (image_byte x.base 0x200001f89 (writesInvokeFrame x) rfl)
    (image_byte x.base 0x200001f8a (writesInvokeFrame x) rfl) (image_byte x.base 0x200001f8b (writesInvokeFrame x) rfl)
    ((image_byte x.base 0x200001f8c (writesInvokeFrame x) (v := x.bump.toUInt64.toUInt8) rfl).trans (UInt8.toUInt8_toUInt64 _))
  rw [seeds] at group
  exact group
private theorem seeds1119 (x : Tx) (branch : x.route = .at1119) :
    Kit.decodeSeeds x.cpiState.mem x.invocation.seedsPtr x.invocation.seedsLen.toNat =
      [[Kit.tagBytes LeanFarms.tagAuth,Kit.bytesAt x.cpiState.mem (x.account 0+8) 32,⟨#[x.bump]⟩]] := by
  rcases x with ⟨i,b,a,k⟩
  cases branch
  let x : Tx := ⟨i,b,a,.at1119⟩
  have group := group_shapeB x.cpiState 0x200001f90 3
    (image_word x.base 0x200001fc0 (writesInvokeFrame x) rfl)
    (image_word x.base 0x200001fc8 (writesInvokeFrame x) rfl) (by decide)
  have seeds := three_seedsB x.cpiState (x.account 0+8) x.bump
    (image_word x.base 0x200001f90 (writesInvokeFrame x) rfl) (image_word x.base 0x200001f98 (writesInvokeFrame x) rfl)
    (image_word x.base 0x200001fa0 (writesInvokeFrame x) rfl) (image_word x.base 0x200001fa8 (writesInvokeFrame x) rfl)
    (image_word x.base 0x200001fb0 (writesInvokeFrame x) rfl) (image_word x.base 0x200001fb8 (writesInvokeFrame x) rfl)
    (image_byte x.base 0x200001f88 (writesInvokeFrame x) rfl) (image_byte x.base 0x200001f89 (writesInvokeFrame x) rfl)
    (image_byte x.base 0x200001f8a (writesInvokeFrame x) rfl) (image_byte x.base 0x200001f8b (writesInvokeFrame x) rfl)
    ((image_byte x.base 0x200001f8c (writesInvokeFrame x) (v := x.bump.toUInt64.toUInt8) rfl).trans (UInt8.toUInt8_toUInt64 _))
  rw [seeds] at group
  exact group
theorem decoded_seeds (x : Tx) :
    Kit.decodeSeeds x.cpiState.mem x.invocation.seedsPtr x.invocation.seedsLen.toNat =
      [[Kit.tagBytes LeanFarms.tagAuth,Kit.bytesAt x.cpiState.mem (x.account 0+8) 32,⟨#[x.bump]⟩]] := by
  cases hr : x.route
  · exact seeds921 x hr
  · exact seeds994 x hr
  · exact seeds1055 x hr
  · exact seeds1119 x hr
end FarmAudit.Guard.Pay.Invoke
