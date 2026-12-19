import FarmAudit.ExitTokenPost
namespace FarmAudit.Guard.Exit
open LeanSVM Spec Spec.Built FarmSafety Parser

private theorem key_far (machine : Machine s pid) (fi : Full s i) (fj : Full s j)
    (k : Nat) (hk : k < 32) (off : UInt64) (hlo : 160 ≤ off.toNat) (hhi : off.toNat ≤ 224) :
    Far (entry s i+8+UInt64.ofNat k) 1 (entry s j+off) 8 := by
  have rgi : InRegion (entry s i) := (machine.laid.2 i (Nat.le_of_lt fi.1)).1
  obtain ⟨_,mi⟩ := rgi
  have rgj : InRegion (entry s j) := (machine.laid.2 j (Nat.le_of_lt fj.1)).1
  obtain ⟨_,mj⟩ := rgj
  have gap : i = j ∨ (entry s i).toNat + 10336 ≤ (entry s j).toNat ∨
      (entry s j).toNat + 10336 ≤ (entry s i).toNat := by
    by_cases eq : i = j
    · exact Or.inl eq
    · by_cases lt : i < j
      · have := LeanFarms.entry_apart machine.laid lt (Nat.le_of_lt fj.1) fi
        exact Or.inr (Or.inl (by omega))
      · have := LeanFarms.entry_apart machine.laid (i := j) (j := i) (by omega) (Nat.le_of_lt fi.1) fj
        exact Or.inr (Or.inr (by omega))
  unfold Far
  simp only [UInt64.toNat_add,UInt64.toNat_ofNat',show (8 : UInt64).toNat = 8 by decide]
  rcases gap with eq | ha | hb
  · subst j; exact ⟨Or.inl (by omega),by omega,by omega⟩
  · exact ⟨Or.inl (by omega),by omega,by omega⟩
  · exact ⟨Or.inr (by omega),by omega,by omega⟩

private theorem packet_key (machine : Machine s pid) (hF : ∀ i < 8, Full s i)
    (done : StakeWritten s m) (i : Nat) (hi : i < 8) :
    let x : ExitPacket := ⟨s,m.env⟩
    Kit.bytesAt x.cpiState.mem (x.account i+8) 32 = keyAt s (entry s i) := by
  let x : ExitPacket := ⟨s,m.env⟩
  obtain ⟨t,agree,_,_,_,effect⟩ := done.saved
  have staged := image_agrees x.base (writesInvokeFrame x) rfl
  have full : Full s i := hF i hi
  have rg : InRegion (entry s i) := (machine.laid.2 i (Nat.le_of_lt full.1)).1
  have baseKey : Kit.bytesAt m.env.mem (entry s i + 8) 32 = keyAt s (entry s i) := by
    apply LeanFarms.bytesAt_eq_iff.mpr
    intro k hk
    have bound : 0x400000000 ≤ (entry s i + 8 + UInt64.ofNat k).toNat := by
      obtain ⟨lo,up⟩ := rg
      simp only [UInt64.toNat_add,UInt64.toNat_ofNat',show (8 : UInt64).toNat = 8 by decide]
      omega
    change m.env.readU8 (entry s i + 8 + UInt64.ofNat k) = _
    rw [effect,r8_w64_far (key_far machine full (hF 1 (by decide)) k hk 160 (by decide) (by decide)),
      r8_w64_far (key_far machine full (hF 0 (by decide)) k hk 224 (by decide) (by decide))]
    exact agree _ bound
  exact (input_key_bytes (base := entry s i) staged rg 8 (by decide)).trans baseKey

private theorem authority (x : ExitPacket) (hm : Machine x.initial pid) (v : Visit x after)
    (keys : ∀ i < 8, Kit.bytesAt x.cpiState.mem (x.account i+8) 32 = keyAt x.initial (x.account i))
    (unsigned : ¬ Signed x.initial (keyAt x.initial (x.account 6))) :
    Kit.createProgramAddress [Kit.tagBytes LeanFarms.tagAuth,keyAt x.initial (x.account 0),⟨#[x.bump]⟩] pid =
      some (keyAt x.initial (x.account 6)) := by
  have names : Kit.signerKeys x.cpiState.mem x.invocation =
      [Kit.bytesAt x.cpiState.mem (x.account 6+8) 32] := by
    unfold Kit.signerKeys; rw [decoded_metas]; rfl
  have signers : Kit.AgaveSigners x.cpiState.cpiHandler (Signed x.initial) pid := Eq.mpr (congrArg (fun h => Kit.AgaveSigners h (Signed x.initial) pid) v.handler) hm.signers
  have auth := keys 6 (by decide)
  rw [auth] at names
  have memKey : keyAt x.initial (x.account 6) ∈ Kit.signerKeys x.cpiState.mem x.invocation := by rw [names]; exact List.mem_cons_self ..
  have found := signers x.cpiState.mem x.invocation v.response _ memKey
  obtain ⟨group,mem,derived⟩ := found.resolve_left unsigned
  rw [decoded_seeds,keys 0 (by decide)] at mem
  obtain rfl := List.mem_singleton.mp mem
  exact derived


structure Evidence (s after : SvmState) (pid : Key) : Prop where
  delta : ExitDelta s after
  bound : s.readU64 (stakeAddr s) ≤ s.readU64 (totalAddr s)
  move : LeanFarms.Moved s after (entry s 4) (entry s 5) (entry s 3) (entry s 6) (s.readU64 (stakeAddr s))
  pda : ¬ Signed s (keyAt s (entry s 6)) →
    Kit.createProgramAddress [Kit.tagBytes LeanFarms.tagAuth,keyAt s (entry s 0),⟨#[s.readU8 (entry s 0+96)]⟩]
      pid = some (keyAt s (entry s 6))

private theorem payment_delta (s e after : SvmState) (r : Nat → UInt64) (fs : List Frame)
    (machine : Machine s pid) (full : ∀ i < 8, Full s i)
    (done : StakeWritten s ⟨r,552,fs,e⟩) (saved : SavedPacket ⟨s,e⟩)
    (eff : TransferEffect (ExitPacket.mk s e).cpiState after (entry s 4+152) (entry s 3+152) (s.readU64 (stakeAddr s))) :
    ExitDelta s after := by
  let x : ExitPacket := ⟨s,e⟩
  have base := writes_suffix machine full done
  have untouched (i : Nat) (hi : i < 8) (h4 : i ≠ 4) (h3 : i ≠ 3) (off : UInt64) (sm : off.toNat ≤ 224) :
      after.readU64 (entry s i+off) = e.readU64 (entry s i+off) :=
    (frame_word eff (small_fields_far machine (full i hi) (full 4 (by decide)) off 152 sm (by decide) (Or.inl h4))
      (small_fields_far machine (full i hi) (full 3 (by decide)) off 152 sm (by decide) (Or.inl h3))).trans
      (staged_word x saved i hi off sm)
  have suf := invocation_suffix x saved base
  have eq (i : Nat) (hi : i < 8) (lo : 2 ≤ i) := suffix_word_at suf machine (full i hi) lo 152 (by decide)
  refine ⟨exit_frame s _ saved done eff,(untouched 1 (by decide) (by decide) (by decide) 160 (by decide)).trans done.stakeZero,
    (untouched 0 (by decide) (by decide) (by decide) 224 (by decide)).trans done.total,?_,?_⟩
  · exact eff.debit.trans (congrArg (fun w : UInt64 => w.toNat - x.amount.toNat) (eq 4 (by decide) (by decide)))
  · exact eff.credit.trans (congrArg (fun w : UInt64 => w.toNat + x.amount.toNat) (eq 3 (by decide) (by decide)))

private theorem evidence_of_packet (s e after : SvmState) (r : Nat → UInt64) (fs : List Frame)
    (machine : Machine s pid) (ld : Loads c s) (full : ∀ i < 8, Full s i)
    (facts : InputsCertified pid c s) (le : s.readU64 (stakeAddr s) ≤ s.readU64 (totalAddr s))
    (done : StakeWritten s ⟨r,552,fs,e⟩) (saved : SavedPacket ⟨s,e⟩)
    (visit : Visit ⟨s,e⟩ after) : Evidence s after pid := by
  let x : ExitPacket := ⟨s,e⟩
  have base := writes_suffix machine full done
  have payment := token_post x machine ld full base saved visit facts
  have keys := packet_key machine full done
  exact ⟨payment_delta s e after r fs machine full done saved payment.effect,le,payment.move,
    authority x machine visit keys⟩

theorem exit_evidence (machine : Machine s pid) (ld : Loads c s) (full : ∀ i < 8, Full s i)
    (facts : InputsCertified pid c s) (tail : IdentityTail .exit s after) : Evidence s after pid := by
  obtain ⟨le,e,r,fs,done,saved,visit⟩ := booked_exit machine full tail
  exact evidence_of_packet s e after r fs machine ld full facts le done saved visit

end FarmAudit.Guard.Exit
