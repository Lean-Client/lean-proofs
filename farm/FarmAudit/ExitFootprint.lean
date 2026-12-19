import FarmAudit.ObservedExit
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

abbrev exitWrites (s : SvmState) : List (UInt64 × Nat) :=
  [(entry s 4+152,8),(entry s 3+152,8),(entry s 1+160,8),(entry s 0+224,8)]

private theorem combine_frame {s e t after : SvmState} {src dst pos farm amt : UInt64}
    (se : LeanFarms.Frame s e 0x400000000 [(pos,8),(farm,8)])
    (et : InputAgrees e t) (eff : TransferEffect t after src dst amt) :
    LeanFarms.Frame s after 0x400000000 [(src,8),(dst,8),(pos,8),(farm,8)] := by
  intro a ha outside
  simp only [List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true] at outside
  obtain ⟨os,od,op,ofarm⟩ := outside
  have apart (b : UInt64) (h : a.toNat < b.toNat ∨ b.toNat+8 ≤ a.toNat) : Kit.Outside a b := by
    unfold Kit.Outside
    simp only [UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,UInt64.toNat_add,UInt64.reduceToNat]
    omega
  exact (eff.frame a (apart _ os) (apart _ od)).trans ((et a ha).trans (se a ha (by
    simpa only [List.forall_mem_cons,List.not_mem_nil,false_imp_iff,implies_true,and_true] using And.intro op ofarm)))

theorem exit_frame (s : SvmState) (m : Mach) (saved : SavedPacket ⟨s,m.env⟩)
    (done : StakeWritten s m)
    (eff : TransferEffect (ExitPacket.mk s m.env).cpiState after
      (entry s 4+152) (entry s 3+152) (s.readU64 (stakeAddr s))) :
    LeanFarms.Frame s after 0x400000000 (exitWrites s) := by
  let x : ExitPacket := ⟨s,m.env⟩
  obtain ⟨pre,agree,_,_,_,eq⟩ := done.saved
  have empty : LeanFarms.Frame s pre 0x400000000 [] := fun a ha _ => agree a ha
  have size (i : Nat) (hi : i < 8) (off : UInt64) (sm : off.toNat ≤ 224) :
      (entry s i+off).toNat + 8 < 2^64 := by
    obtain ⟨_,up⟩ := saved.region i hi
    change (entry s i).toNat + 2^24 < 2^64 at up
    rw [UInt64.toNat_add]; omega
  have stake : LeanFarms.Frame s m.env 0x400000000 [(stakeAddr s,8),(totalAddr s,8)] := by
    rw [eq]
    exact (empty.write64 _ _ (size 0 (by decide) 224 (by decide))).write64 _ _ (size 1 (by decide) 160 (by decide))
  have et : InputAgrees x.base x.cpiState := image_agrees x.base (writesInvokeFrame x) rfl
  exact combine_frame (t := x.cpiState) (amt := x.amount) stake et eff

theorem suffix_word_at (suf : SuffixAgrees s t) (machine : Machine s pid) (fi : Full s i)
    (lo : 2 ≤ i) (off : UInt64) (sm : off.toNat ≤ 224) :
    t.readU64 (entry s i+off) = s.readU64 (entry s i+off) := by
  apply Kit.readU64_congr
  intro k hk
  have hk' := UInt64.lt_iff_toNat_lt.mp hk
  change k.toNat < 8 at hk'
  rw [UInt64.add_assoc]
  apply suffix_at suf machine fi lo
  rw [UInt64.toNat_add]; omega

/-- End-to-end observations tied to the input state and the terminal state of one execution. -/
structure ExitDelta (s after : SvmState) : Prop where
  frame : LeanFarms.Frame s after 0x400000000 (exitWrites s)
  zero : after.readU64 (stakeAddr s) = 0
  total : after.readU64 (totalAddr s) = s.readU64 (totalAddr s) - s.readU64 (stakeAddr s)
  debit : (after.readU64 (entry s 4+152)).toNat = (s.readU64 (entry s 4+152)).toNat - (s.readU64 (stakeAddr s)).toNat
  credit : (after.readU64 (entry s 3+152)).toNat = (s.readU64 (entry s 3+152)).toNat + (s.readU64 (stakeAddr s)).toNat

theorem observed_delta (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) (facts : PrincipalFacts pid c p)
    (observed : (ofBuild lean_farms).run s after) : ExitDelta s after := by
  obtain ⟨e,r,fs,done,saved,eff⟩ := observed_effect machine loads call facts observed
  let x : ExitPacket := ⟨s,e⟩
  have full : ∀ i < 8, Full s i := call.full
  have untouched (i : Nat) (hi : i < 8) (h4 : i ≠ 4) (h3 : i ≠ 3) (off : UInt64) (sm : off.toNat ≤ 224) :
      after.readU64 (entry s i+off) = e.readU64 (entry s i+off) :=
    (frame_word eff (small_fields_far machine (full i hi) (full 4 (by decide)) off 152 sm (by decide) (Or.inl h4))
      (small_fields_far machine (full i hi) (full 3 (by decide)) off 152 sm (by decide) (Or.inl h3))).trans
      (staged_word x saved i hi off sm)
  have suf := invocation_suffix x saved (stake_suffix machine call done)
  have eq (i : Nat) (hi : i < 8) (lo : 2 ≤ i) := suffix_word_at suf machine (full i hi) lo 152 (by decide)
  refine ⟨exit_frame s _ saved done eff,(untouched 1 (by decide) (by decide) (by decide) 160 (by decide)).trans done.stakeZero,
    (untouched 0 (by decide) (by decide) (by decide) 224 (by decide)).trans done.total,?_,?_⟩
  · exact eff.debit.trans (congrArg (fun w : UInt64 => w.toNat - x.amount.toNat) (eq 4 (by decide) (by decide)))
  · exact eff.credit.trans (congrArg (fun w : UInt64 => w.toNat + x.amount.toNat) (eq 3 (by decide) (by decide)))
end FarmAudit
