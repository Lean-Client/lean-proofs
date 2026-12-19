import FarmAudit.LiveViews
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

abbrev vaultOf (c : Chain) (p : Key) := stakeVault LeanFarms.adapter c (farmOf LeanFarms.adapter c p)

theorem exit_amount (s : SvmState) (loads : Loads c s) (call : ExitCall LeanFarms.adapter pid c s p d) :
    (s.readU64 (stakeAddr s)).toNat = stakeOf LeanFarms.adapter c p := by
  have id : keyAt s (entry s 1) = p := call.pos.1
  have len : (c (keyAt s (entry s 1))).len = 104 := id ▸ call.pos.2.2.1
  have h := LeanFarms.ld_u64 loads (call.full 1 (by decide)) 72 (by rw [← LeanFarms.ld_len loads (call.full 1 (by decide)),len]; decide)
  rw [UInt64.add_assoc,id] at h
  exact congrArg UInt64.toNat h.symm

theorem stake_covered (call : ExitCall LeanFarms.adapter pid c s p d) (inv : LeanFarms.Inv pid c) :
    stakeOf LeanFarms.adapter c p ≤ tokenAmount (c (vaultOf c p)) := by
  have hp : LeanFarms.IsPosRec pid c p := ⟨call.pos.2.1,call.pos.2.2.1,call.pos.2.2.2.1⟩
  have h := inv.vault (vaultOf c p) [p] [] (by simp) List.nodup_nil
    (fun q hq => by obtain rfl := List.mem_singleton.mp hq; exact ⟨hp,rfl⟩)
    (fun _ h => (List.not_mem_nil h).elim)
  change LeanFarms.qAmt (c p) ≤ _
  simpa using h

theorem account_evidence (x : ExitPacket) (machine : Machine x.initial pid) (loads : Loads c x.initial)
    (call : ExitCall LeanFarms.adapter pid c x.initial p d) (base : SuffixAgrees x.initial x.base)
    (t : SvmState) (suf : SuffixAgrees x.initial t) (idx : Nat) (hi : idx < 8) (lo : 2 ≤ idx)
    (ip : UInt64) (small : ip.toNat + 24 ≤ 0x400000000) :
    let i := viewInfo x idx ip
    (chainAccount x.initial c idx).Same (view t (x.account idx)) ∧
      i.dataLen = (chainAccount x.initial c idx).len ∧ InInput i := by
  have full := call.full idx hi
  have len := suffix_len base machine full lo
  have eq := LeanFarms.ld_len loads full
  have rg := (machine.laid.2 idx (Nat.le_of_lt full.1)).1
  have size := LeanFarms.entry_len machine.laid full
  exact ⟨suffix_view suf machine loads full lo,len.trans eq.symm,
    serial_info _ _ _ _ _ small rg (by rw [len]; exact size)⟩

theorem raw_mint_key {A : Account} {t : SvmState} (same : A.Same (view t a))
    (off : UInt64) (h : off.toNat + 32 ≤ A.len.toNat) :
    Kit.bytesAt t.mem (a+88+off) 32 = A.key off :=
  ((same.key h).trans (LeanFarms.view_key t a off)).symm

theorem raw_balance {A : Account} {t : SvmState} (same : A.Same (view t a))
    (h : 165 ≤ A.len.toNat) :
    (Kit.rd t.mem (a+88+64)).toNat = tokenAmount A := by
  exact congrArg UInt64.toNat ((same.u64 (o := 64) (Nat.le_trans (by decide) h)).trans (LeanFarms.view_u64 t a 64)).symm
end FarmAudit
