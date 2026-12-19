import FarmAudit.OpenProbeCpiDecode
namespace FarmAudit.Guard.Opening.Probe
open LeanSVM Spec Spec.Built FarmSafety

private theorem group_shape (e : SvmState) (start : UInt64) (n : Nat)
    (ptr : e.readU64 0x200001fa8 = start) (len : e.readU64 0x200001fb0 = UInt64.ofNat n)
    (bound : n < 2^64) :
    Kit.decodeSeeds e.mem 0x200001fa8 1 = [Kit.decodeSeedGroup e.mem start n] := by
  change [Kit.decodeSeedGroup e.mem (e.readU64 0x200001fa8) (e.readU64 0x200001fb0).toNat] = _
  rw [ptr,len,UInt64.toNat_ofNat',Nat.mod_eq_of_lt bound]

private theorem three_seeds (e : SvmState) (farm : UInt64) (bump : UInt8)
    (p0 : e.readU64 0x200001f78 = 0x200001f70) (n0 : e.readU64 0x200001f80 = 4)
    (p1 : e.readU64 0x200001f88 = farm) (n1 : e.readU64 0x200001f90 = 32)
    (p2 : e.readU64 0x200001f98 = 0x200001f74) (n2 : e.readU64 0x200001fa0 = 1)
    (b0 : e.mem 0x200001f70 = 102) (b1 : e.mem 0x200001f71 = 97)
    (b2 : e.mem 0x200001f72 = 114) (b3 : e.mem 0x200001f73 = 109)
    (last : e.mem 0x200001f74 = bump) :
    Kit.decodeSeedGroup e.mem 0x200001f78 3 =
      [Kit.tagBytes LeanFarms.tagAuth,Kit.bytesAt e.mem farm 32,⟨#[bump]⟩] := by
  change [Kit.bytesAt e.mem (e.readU64 0x200001f78) (min (e.readU64 0x200001f80).toNat 33),
    Kit.bytesAt e.mem (e.readU64 0x200001f88) (min (e.readU64 0x200001f90).toNat 33),
    Kit.bytesAt e.mem (e.readU64 0x200001f98) (min (e.readU64 0x200001fa0).toNat 33)] = _
  rw [p0,n0,p1,n1,p2,n2]
  change [Kit.bytesAt e.mem 0x200001f70 4,Kit.bytesAt e.mem farm 32,Kit.bytesAt e.mem 0x200001f74 1] = _
  rw [Kit.bytesAt_four,Kit.bytesAt_one]
  change [ByteArray.mk #[e.mem 0x200001f70,e.mem 0x200001f71,e.mem 0x200001f72,e.mem 0x200001f73],_,ByteArray.mk #[e.mem 0x200001f74]] = _
  rw [b0,b1,b2,b3,last]; rfl

theorem decoded_seeds (x : Tx) :
    Kit.decodeSeeds x.cpiState.mem x.invocation.seedsPtr x.invocation.seedsLen.toNat =
      [[Kit.tagBytes LeanFarms.tagAuth,Kit.bytesAt x.cpiState.mem (x.account 0+8) 32,⟨#[x.bump]⟩]] := by
  have group := group_shape x.cpiState 0x200001f78 3
    (image_word x.base 0x200001fa8 (writesInvokeFrame x) rfl)
    (image_word x.base 0x200001fb0 (writesInvokeFrame x) rfl) (by decide)
  have seeds := three_seeds x.cpiState (x.account 0+8) x.bump
    (image_word x.base 0x200001f78 (writesInvokeFrame x) rfl) (image_word x.base 0x200001f80 (writesInvokeFrame x) rfl)
    (image_word x.base 0x200001f88 (writesInvokeFrame x) rfl) (image_word x.base 0x200001f90 (writesInvokeFrame x) rfl)
    (image_word x.base 0x200001f98 (writesInvokeFrame x) rfl) (image_word x.base 0x200001fa0 (writesInvokeFrame x) rfl)
    (image_byte x.base 0x200001f70 (writesInvokeFrame x) rfl) (image_byte x.base 0x200001f71 (writesInvokeFrame x) rfl)
    (image_byte x.base 0x200001f72 (writesInvokeFrame x) rfl) (image_byte x.base 0x200001f73 (writesInvokeFrame x) rfl)
    (image_byte x.base 0x200001f74 (writesInvokeFrame x) (v := x.bump) rfl)
  rw [seeds] at group
  exact group
end FarmAudit.Guard.Opening.Probe
