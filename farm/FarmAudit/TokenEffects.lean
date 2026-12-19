import FarmAudit.LiveExit
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

structure TransferEffect (before after : SvmState) (src dst amt : UInt64) : Prop where
  debit : (after.readU64 src).toNat = (before.readU64 src).toNat - amt.toNat
  credit : (after.readU64 dst).toNat = (before.readU64 dst).toNat + amt.toNat
  frame : ∀ a, Kit.Outside a src → Kit.Outside a dst → after.mem a = before.mem a

theorem transfer_effect {t after : SvmState} (ix : CpiInvocation) (src mint dst auth : CpiAccountInfo)
    (prog : Key) (h1 : Kit.TransferCheckedSpec t.cpiHandler Kit.tokenProgramKey)
    (h2 : TransferChecked2022Spec t.cpiHandler)
    (invoke : sysInvokeSignedC ixp ips il sp sl t = .ok 0 after)
    (args : ix = decodeCpiInvocation t.mem ixp ips il sp sl)
    (pidAt : Kit.bytesAt t.mem ix.progKeyPtr 32 = prog)
    (mi : MintInfo prog t.mem mint) (len : ix.dataLen = 10) (op : t.mem ix.dataPtr = 12)
    (infos : ix.infos = [src,mint,dst,auth]) (apart : Kit.Apart (src.dataPtr+64) (dst.dataPtr+64))
    (size : src.dataLen ≤ 10485760 ∧ dst.dataLen ≤ 10485760) :
    TransferEffect t after (src.dataPtr+64) (dst.dataPtr+64) (t.readU64 (ix.dataPtr+1)) := by
  have result {P : Kit.Mem → UInt64 → UInt64 → Prop} {k}
      (spec : Kit.TransferCheckedSpecFor P t.cpiHandler k) (key : Kit.key t ix.progKeyPtr = k)
      (ok : P t.mem mint.dataPtr mint.dataLen) := Kit.sysInvokeSignedC_transferChecked spec invoke args key
        (by rw [len]; decide) op infos apart size ok
  obtain ⟨_,_,cases⟩ := mi
  rcases cases with h | h
  · obtain ⟨_,_,_,_,a,_,b,_,fr⟩ := result h1 (LeanFarms.tokenProgram_key_iff.mpr (pidAt.trans h.1)) trivial
    exact ⟨a,b,fr⟩
  · obtain ⟨_,_,_,_,a,_,b,_,fr⟩ := result h2 (LeanFarms.token2022_key_iff.mpr (pidAt.trans h.1)) h.2.2
    exact ⟨a,b,fr⟩

theorem balances_apart (machine : Machine s pid) (f3 : Full s 3) (f4 : Full s 4) :
    Kit.Apart (entry s 4+88+64) (entry s 3+88+64) := by
  obtain ⟨_,u3⟩ := (machine.laid.2 3 (Nat.le_of_lt f3.1)).1
  obtain ⟨_,u4⟩ := (machine.laid.2 4 (Nat.le_of_lt f4.1)).1
  have gap := LeanFarms.entry_apart machine.laid (i := 3) (j := 4) (by decide) (Nat.le_of_lt f4.1) f3
  change (entry s 3).toNat + 2^24 < 2^64 at u3
  change (entry s 4).toNat + 2^24 < 2^64 at u4
  unfold Kit.Apart
  simp only [UInt64.le_iff_toNat_le,UInt64.toNat_add, UInt64.reduceToNat]
  exact ⟨Or.inr (by omega),by omega,by omega⟩
end FarmAudit
