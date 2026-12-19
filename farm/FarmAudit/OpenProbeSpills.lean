import FarmAudit.OpenProbeInput
namespace FarmAudit.Guard.Opening.Probe
open LeanSVM Spec Spec.Built FarmSafety Parser

structure Spills (s t : SvmState) : Prop where
  mint : t.readU64 0x200001f28 = entry s 4
  source : t.readU64 0x200001f30 = entry s 2
  authority : t.readU64 0x200001f40 = entry s 5
  nonce : t.readU64 0x200001f20 = bump s
  precision : t.readU64 0x200001f08 = decimals s
  program : t.readU64 0x200001f38 = entry s 6

private theorem low_word (x : Funding.Tx) (hm : Machine x.initial pid) (full : ∀ i < 8, Full x.initial i)
    (paid : Funding.PaidTransfer x t) (a : UInt64) (bound : a.toNat+8 ≤ 0x400000000) :
    t.readU64 a = x.cpiState.readU64 a := by
  have apart (i : Nat) (hi : i < 8) : Far a 8 (x.account i + 152) 8 := by
    have region : InRegion (x.account i) := (hm.laid.2 _ (Nat.le_of_lt (full i hi).1)).1
    obtain ⟨lo,up⟩ := region
    unfold Far
    simp only [UInt64.toNat_add,UInt64.reduceToNat]
    change (_ ∨ _) ∧ _ ∧ _
    change (a.toNat+8 ≤ ((x.account i).toNat+152)%2^64 ∨ _) ∧ _ ∧ _
    exact ⟨Or.inl (by omega),by omega,by omega⟩
  exact frame_word paid.effect (apart 2 (by decide)) (apart 3 (by decide))

theorem from_funding (hm : Machine s pid) (full : ∀ i < 8, Full s i) (v : FundedAt s e after f r) :
    Spills s (Funding.packet s e).afterCpi := by
  obtain ⟨old,saved⟩ := v.saved
  have orig := Funding.spills saved
  have auth0 : e.readU64 0x200001f40 = entry s 5 := saved.2.2.2.2.2.2.1
  have auth : (initialized s e).readU64 0x200001f40 = entry s 5 :=
    (image_word (withClock s e) _ (recordWrites s) rfl).trans
      ((image_word (parameters s e) _ (clockWrites _) rfl).trans ((image_word e 0x200001f40 (scheduleWrites s) rfl).trans auth0))
  have nonce : (initialized s e).readU64 0x200001f20 = bump s :=
    (image_word (withClock s e) _ (recordWrites s) rfl).trans
      ((image_word (parameters s e) _ (clockWrites _) rfl).trans (image_word e 0x200001f20 (scheduleWrites s) rfl))
  let x := Funding.packet s e
  have low := low_word x hm full v.paid
  constructor
  · exact (low 0x200001f28 (by decide)).trans ((image_word x.base 0x200001f28 (Funding.writesInvokeFrame x) rfl).trans orig.mint)
  · exact (low 0x200001f30 (by decide)).trans ((image_word x.base 0x200001f30 (Funding.writesInvokeFrame x) rfl).trans orig.source)
  · exact (low 0x200001f40 (by decide)).trans ((image_word x.base 0x200001f40 (Funding.writesInvokeFrame x) rfl).trans auth)
  · exact (low 0x200001f20 (by decide)).trans ((image_word x.base 0x200001f20 (Funding.writesInvokeFrame x) rfl).trans nonce)
  · exact (low 0x200001f08 (by decide)).trans ((image_word x.base 0x200001f08 (Funding.writesInvokeFrame x) rfl).trans orig.dec)
  · exact (low 0x200001f38 (by decide)).trans ((image_word x.base 0x200001f38 (Funding.writesInvokeFrame x) rfl).trans orig.token)

end FarmAudit.Guard.Opening.Probe
