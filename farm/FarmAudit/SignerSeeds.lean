import FarmAudit.DecodePacket
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

private theorem group_shape (e : SvmState) (start : UInt64) (n : Nat)
    (ptr : e.readU64 0x200001ff0 = start) (len : e.readU64 0x200001ff8 = UInt64.ofNat n)
    (bound : n < 2^64) :
    Kit.decodeSeeds e.mem 0x200001ff0 1 = [Kit.decodeSeedGroup e.mem start n] := by
  change [Kit.decodeSeedGroup e.mem (e.readU64 0x200001ff0) (e.readU64 0x200001ff8).toNat] = _
  rw [ptr,len,UInt64.toNat_ofNat',Nat.mod_eq_of_lt bound]

private theorem three_seeds (e : SvmState) (farm : UInt64) (bump : UInt8)
    (p0 : e.readU64 0x200001fc0 = 0x200001fb8) (n0 : e.readU64 0x200001fc8 = 4)
    (p1 : e.readU64 0x200001fd0 = farm) (n1 : e.readU64 0x200001fd8 = 32)
    (p2 : e.readU64 0x200001fe0 = 0x200001fbc) (n2 : e.readU64 0x200001fe8 = 1)
    (b0 : e.mem 0x200001fb8 = 102) (b1 : e.mem 0x200001fb9 = 97)
    (b2 : e.mem 0x200001fba = 114) (b3 : e.mem 0x200001fbb = 109)
    (last : e.mem 0x200001fbc = bump) :
    Kit.decodeSeedGroup e.mem 0x200001fc0 3 =
      [Kit.tagBytes LeanFarms.tagAuth,Kit.bytesAt e.mem farm 32,⟨#[bump]⟩] := by
  change [Kit.bytesAt e.mem (e.readU64 0x200001fc0) (min (e.readU64 0x200001fc8).toNat 33),
    Kit.bytesAt e.mem (e.readU64 0x200001fd0) (min (e.readU64 0x200001fd8).toNat 33),
    Kit.bytesAt e.mem (e.readU64 0x200001fe0) (min (e.readU64 0x200001fe8).toNat 33)] = _
  rw [p0,n0,p1,n1,p2,n2]
  change [Kit.bytesAt e.mem 0x200001fb8 4,Kit.bytesAt e.mem farm 32,Kit.bytesAt e.mem 0x200001fbc 1] = _
  rw [Kit.bytesAt_four,Kit.bytesAt_one]
  change [ByteArray.mk #[e.mem 0x200001fb8,e.mem 0x200001fb9,e.mem 0x200001fba,e.mem 0x200001fbb],_,ByteArray.mk #[e.mem 0x200001fbc]] = _
  rw [b0,b1,b2,b3,last]; rfl

theorem decoded_seeds (x : ExitPacket) :
    Kit.decodeSeeds x.cpiState.mem x.invocation.seedsPtr x.invocation.seedsLen.toNat =
      [[Kit.tagBytes LeanFarms.tagAuth,Kit.bytesAt x.cpiState.mem (x.account 0+8) 32,⟨#[x.bump]⟩]] := by
  have group := group_shape x.cpiState 0x200001fc0 3
    (image_word x.base 0x200001ff0 (writesInvokeFrame x) rfl)
    (image_word x.base 0x200001ff8 (writesInvokeFrame x) rfl) (by decide)
  have seeds := three_seeds x.cpiState (x.account 0+8) x.bump
    (image_word x.base 0x200001fc0 (writesInvokeFrame x) rfl) (image_word x.base 0x200001fc8 (writesInvokeFrame x) rfl)
    (image_word x.base 0x200001fd0 (writesInvokeFrame x) rfl) (image_word x.base 0x200001fd8 (writesInvokeFrame x) rfl)
    (image_word x.base 0x200001fe0 (writesInvokeFrame x) rfl) (image_word x.base 0x200001fe8 (writesInvokeFrame x) rfl)
    (image_byte x.base 0x200001fb8 (writesInvokeFrame x) rfl) (image_byte x.base 0x200001fb9 (writesInvokeFrame x) rfl)
    (image_byte x.base 0x200001fba (writesInvokeFrame x) rfl) (image_byte x.base 0x200001fbb (writesInvokeFrame x) rfl)
    ((image_byte x.base 0x200001fbc (writesInvokeFrame x) (v := x.bump.toUInt64.toUInt8) rfl).trans (UInt8.toUInt8_toUInt64 _))
  rw [seeds] at group
  exact group
end FarmAudit
