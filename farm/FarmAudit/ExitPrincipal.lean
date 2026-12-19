import FarmAudit.ExitWords
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

private theorem add_eq {a b c d : Nat} (h : a=b) (k : c=d) : a+c=b+d := by rw [h,k]

private theorem state_word (t : SvmState) (a : UInt64) : t.readU64 a = Kit.rd t.mem a := rfl

/-- Return of principal on a loaded chain satisfying the farm invariant. -/

theorem exit_principal_of_inv (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) (inv : LeanFarms.Inv pid c)
    (live : TransferCheckedLive s.cpiHandler (Signed s) pid) :
    ∃ after, (ofBuild lean_farms).run s after ∧ ∀ c', Stores c s after c' →
      stakeOf LeanFarms.adapter c' p = 0 ∧
      tokenAmount (c' d) = tokenAmount (c d) + stakeOf LeanFarms.adapter c p := by
  obtain ⟨n,e,r,fs,done,saved,effect,path⟩ := exit_effect machine loads call inv live
  let x : ExitPacket := ⟨s,e⟩
  refine ⟨x.afterCpi,⟨n,path⟩,?_⟩
  intro c' store
  have full : ∀ i < 8, Full s i := call.full
  have far (i : Nat) (hi : i < 8) (off : UInt64) (small : off.toNat ≤ 224)
      (hs : i ≠ 4 ∨ off.toNat+8 ≤ 152 ∨ 160 ≤ off.toNat)
      (hd : i ≠ 3 ∨ off.toNat+8 ≤ 152 ∨ 160 ≤ off.toNat) :
      x.afterCpi.readU64 (x.account i+off) = e.readU64 (x.account i+off) :=
    (frame_word effect (small_fields_far machine (full i hi) (full 4 (by decide)) off 152 small (by decide) hs)
      (small_fields_far machine (full i hi) (full 3 (by decide)) off 152 small (by decide) hd)).trans
      (staged_word x saved i hi off small)
  have len (i : Nat) (hi : i < 8) : x.afterCpi.readU64 (x.account i+80) = (chainAccount s c i).len :=
    ((far i hi 80 (by decide) (Or.inr (Or.inl (by decide))) (Or.inr (Or.inl (by decide)))).trans
      (stored_headers machine call done i hi)).trans (LeanFarms.ld_len loads (full i hi)).symm
  have pos : keyAt s (entry s 1) = p := call.pos.1
  have dest : keyAt s (entry s 3) = d := call.dest
  have pl : (chainAccount s c 1).len = 104 := by change (c (keyAt s (entry s 1))).len = _; rw [pos]; exact call.pos.2.2.1
  have dl : 165 ≤ (chainAccount s c 3).len.toNat := by
    change 165 ≤ (c (keyAt s (entry s 3))).len.toNat
    rw [dest]; exact (LeanFarms.Plain.le call.destToken.2.1).1
  have ps := LeanFarms.st_u64 store (full 1 (by decide)) 72 (by rw [len 1 (by decide),pl]; decide)
  have ds := LeanFarms.st_u64 store (full 3 (by decide)) 64 (by rw [len 3 (by decide)]; exact Nat.le_trans (by decide) dl)
  rw [pos,UInt64.add_assoc] at ps
  rw [dest,UInt64.add_assoc] at ds
  have zero := (far 1 (by decide) 160 (by decide) (Or.inl (by decide)) (Or.inl (by decide))).trans done.stakeZero
  have base := stake_suffix machine call done
  have pre := suffix_view (invocation_suffix x saved base) machine loads (i := 3) (full 3 (by decide)) (by decide)
  have bal := raw_balance pre dl
  have bal' : (x.cpiState.readU64 (x.account 3+88+64)).toNat = tokenAmount (chainAccount s c 3) := (congrArg UInt64.toNat (state_word x.cpiState _)).trans bal
  rw [UInt64.add_assoc] at bal'
  have b : tokenAmount (chainAccount s c 3) = tokenAmount (c d) := congrArg (fun k => tokenAmount (c k)) dest
  have received := effect.credit.trans (add_eq (bal'.trans b) (exit_amount s loads call))
  exact ⟨congrArg UInt64.toNat (ps.trans zero),(congrArg UInt64.toNat ds).trans received⟩
end FarmAudit
