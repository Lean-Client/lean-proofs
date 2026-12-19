import FarmAudit.OpenHeader
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser

def OldOrFresh (op : FarmOp) (c : Chain) (s : SvmState) (pid : Key) : Prop :=
  let k := keyAt s (entry s 0)
  s.readU8 (entry s 0+2) ≠ 0 ∧
    if op = .openFarm then Signed s k ∧ (c k).owner = pid ∧ (c k).len = 152 ∧ (c k).u64 0 = 0
    else IsFarm LeanFarms.adapter pid c k

def WireHeader (op : FarmOp) (e : SvmState) (farm program : UInt64) : Prop :=
  if op = .openFarm then FreshHeader e farm program else FarmHeader e farm program

theorem loaded_guard (hm : Machine s pid) (loads : Loads c s) (full : Full s 0)
    (wire : dataLen s = op.length) (agree : InputAgrees s e)
    (checked : WireHeader op e (entry s 0) (dataPtr s + dataLen s)) : OldOrFresh op c s pid := by
  let a := entry s 0
  let endPtr := entry s (count s)
  have byte (i : UInt64) (small : i.toNat ≤ 2) : e.readU8 (a+i) = s.readU8 (a+i) := by
    apply agree
    change 0x400000000 ≤ ((0x400000008 : UInt64)+i).toNat
    rw [UInt64.toNat_add]; change 0x400000000 ≤ (0x400000008+i.toNat) % (2^64); omega
  have word : e.readU64 (a+88) = s.readU64 (a+88) := by
    apply Kit.readU64_congr
    intro k hk
    apply agree
    have bound := UInt64.lt_iff_toNat_lt.mp hk
    change k.toNat < 8 at bound
    change 0x400000000 ≤ ((0x400000060 : UInt64)+k).toNat
    rw [UInt64.toNat_add]; change 0x400000000 ≤ (0x400000060+k.toNat) % (2^64); omega
  have fr : InRegion a := (hm.laid.2 0 (Nat.zero_le _)).1
  have last : InRegion endPtr := (hm.laid.2 _ (Nat.le_refl _)).1
  have ptr : dataPtr s + dataLen s = endPtr + (8+op.length) := by rw [wire]; exact UInt64.add_assoc ..
  have small : ((8:UInt64)+op.length).toNat ≤ 104 := by cases op <;> decide
  have owner (eq : keyEqB e (a+40) (dataPtr s+dataLen s) = true) :
      (c (keyAt s a)).owner = pid := by
    have eqKeys : Kit.key e (a+40) = Kit.key e (dataPtr s+dataLen s) := by
      simpa only [keyEqB,Bool.and_eq_true,beq_iff_eq,Kit.key,Prod.mk.injEq,and_assoc] using eq
    have bytes := LeanFarms.key_eq_iff.mp eqKeys
    rw [input_key_bytes agree fr 40 (by decide),ptr,input_key_bytes agree last _ small,←ptr] at bytes
    exact (LeanFarms.ld_owner loads full).trans (bytes.trans hm.program)
  have common (tag : UInt64) (write : e.readU8 (a+2) ≠ 0)
      (eq : keyEqB e (a+40) (dataPtr s+dataLen s) = true)
      (len : e.readU64 (a+80) = 152) (magic : e.readU64 (a+88) = tag) :
      s.readU8 (a+2) ≠ 0 ∧ (c (keyAt s a)).owner = pid ∧ (c (keyAt s a)).len = 152 ∧
        (c (keyAt s a)).u64 0 = tag := by
    rw [byte 2 (by decide)] at write
    rw [input_word agree fr 80 (by decide)] at len
    rw [word] at magic
    have value := LeanFarms.ld_u64 loads full 0 (by change (0:UInt64).toNat + 8 ≤ (s.readU64 (a+80)).toNat; rw [len]; decide)
    rw [UInt64.add_zero] at value
    exact ⟨write,owner eq,(LeanFarms.ld_len loads full).trans len,value.trans magic⟩
  by_cases fresh : op = .openFarm
  · obtain ⟨sig,w,ownerKey,len,tag⟩ : FreshHeader e a _ := by simpa [WireHeader,fresh] using checked
    rw [byte 1 (by decide)] at sig
    obtain ⟨w,ho,hl,ht⟩ := common _ w ownerKey len tag
    exact ⟨w,by simp [fresh]; exact ⟨⟨0,full,sig,rfl⟩,ho,hl,ht⟩⟩
  · obtain ⟨w,ownerKey,len,tag⟩ : FarmHeader e a _ := by simpa [WireHeader,fresh] using checked
    obtain ⟨w,ho,hl,ht⟩ := common _ w ownerKey len tag
    exact ⟨w,by simp [fresh]; exact ⟨ho,hl,ht⟩⟩
end FarmAudit.Guard
