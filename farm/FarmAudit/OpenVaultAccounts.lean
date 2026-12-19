import FarmAudit.OpenVaultPair
namespace FarmAudit.Guard.Opening
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

private theorem account_vault (hm : Machine s pid) (ld : Loads c s) (fi : Full s i) (fa : Full s a)
    (ag : InputAgrees s e) (ok : VaultOk e (entry s i) (entry s a)) :
    IsVault (chainAccount s c i) (keyAt s (entry s a)) := by
  have region : InRegion (entry s i) := (hm.laid.2 _ (Nat.le_of_lt fi.1)).1
  have auth : InRegion (entry s a) := (hm.laid.2 _ (Nat.le_of_lt fa.1)).1
  have byte (o : UInt64) (lim : o.toNat ≤ 300) : e.mem (entry s i+o) = s.mem (entry s i+o) := by
    apply ag
    obtain ⟨lo,hi⟩ := region
    rw [UInt64.toNat_add]; omega
  have u32 (o : UInt64) (lim : o.toNat ≤ 254) : e.readU32 (entry s i+o) = s.readU32 (entry s i+o) := by
    unfold SvmState.readU32
    simp only [UInt64.add_assoc]
    rw [byte o (by omega),byte (o+1) (by rw [UInt64.toNat_add]; change (o.toNat+1)%_ ≤ 300; omega),
      byte (o+2) (by rw [UInt64.toNat_add]; change (o.toNat+2)%_ ≤ 300; omega),
      byte (o+3) (by rw [UInt64.toNat_add]; change (o.toNat+3)%_ ≤ 300; omega)]
  have k120 : Kit.key e (entry s i+120) = Kit.key s (entry s i+120) := by
    apply key_eq_iff.mpr
    apply bytesAt_eq_iff.mpr
    intro j hj
    rw [UInt64.add_assoc]
    apply byte
    rw [UInt64.toNat_add,UInt64.toNat_ofNat']; change (120+j%2^64)%2^64 ≤ 300; omega
  have k40 := key_eq_iff.mpr (input_key_bytes ag region 40 (by decide))
  have k8 := key_eq_iff.mpr (input_key_bytes ag auth 8 (by decide))
  have b253 : e.readU8 (entry s i+253) = s.readU8 (entry s i+253) := byte _ (by decide)
  have b196 : e.readU8 (entry s i+196) = s.readU8 (entry s i+196) := byte _ (by decide)
  apply vault_of_ok ld fi (a := a)
  unfold VaultOk at ok ⊢
  rwa [k40,k8,k120,input_word ag region 80 (by decide),b253,b196,u32 254 (by decide),
    u32 160 (by decide),u32 197 (by decide),u32 217 (by decide)] at ok

structure VaultAccountsChecked (s : SvmState) (c : Chain) : Prop where
  stake : IsVault (chainAccount s c 7) (keyAt s (entry s 5))
  reward : IsVault (chainAccount s c 3) (keyAt s (entry s 5))
  distinct : keyAt s (entry s 7) ≠ keyAt s (entry s 3)

theorem vault_accounts_checked (hm : Machine s pid) (ld : Loads c s) (full : ∀ i < 8, Full s i)
    (ag : InputAgrees s e) (pair : VaultPair s e) : VaultAccountsChecked s c :=
  ⟨account_vault hm ld (full 7 (by decide)) (full 5 (by decide)) ag pair.stake,
   account_vault hm ld (full 3 (by decide)) (full 5 (by decide)) ag pair.reward,
   key_ne hm (full 7 (by decide)) (full 3 (by decide)) (by decide)⟩

end FarmAudit.Guard.Opening
