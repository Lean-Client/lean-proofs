import FarmAudit.OpenProbeEffect
namespace FarmAudit.Guard.Opening
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

structure OpenReturn (pid : Key) (s e after : SvmState) : Prop where
  inputs : InputAgrees (Funding.packet s e).afterCpi after
  authority : Kit.createProgramAddress [Kit.tagBytes tagAuth,keyAt s (entry s 0),⟨#[s.readU8 (dataPtr s+1)]⟩] pid = some (keyAt s (entry s 5))

set_option maxRecDepth 4096 in
theorem returned (hm : Machine s pid) (full : ∀ i < 8, Full s i) (ld : Loads c s)
    (ck : CheckedOpen pid s c) (v : FundedAt s e after f r) : OpenReturn pid s e after := by
  let x := Probe.packet s e
  have z := Probe.visit hm full v
  have eq := Probe.unchanged hm full ld ck v z
  have inp : InputAgrees x.base after := fun a ha =>
    (congrFun eq a).trans (image_agrees x.base (Probe.writesInvokeFrame x) rfl a ha)
  have keys := Probe.packet_key hm full v
  have uns : ¬ Signed s (keyAt s (entry s 5)) := by
    rintro ⟨i,fullI,flag,key⟩
    have := hm.distinct i 5 fullI (full 5 (by decide)) key
    subst i
    exact flag ck.2.1.authorityFlag
  have names : Kit.signerKeys x.cpiState.mem x.invocation = [keyAt s (entry s 5)] := by
    unfold Kit.signerKeys
    rw [Probe.decoded_metas]
    exact congrArg (fun k => [k]) (keys 5 (by decide))
  have mem : keyAt s (entry s 5) ∈ Kit.signerKeys x.cpiState.mem x.invocation := by rw [names]; exact List.mem_cons_self ..
  have signs : Kit.AgaveSigners x.cpiState.cpiHandler (Signed s) pid :=
    Eq.mpr (congrArg (fun h => Kit.AgaveSigners h (Signed s) pid) z.handler) hm.signers
  obtain ⟨gr,bind,addr⟩ := (signs _ x.invocation z.response _ mem).resolve_left uns
  rw [Probe.decoded_seeds,keys 0 (by decide)] at bind
  obtain rfl := List.mem_singleton.mp bind
  exact ⟨inp,addr⟩

theorem final_balances (hm : Machine s pid) (full : ∀ i < 8, Full s i) (v : FundedAt s e after f r)
    (ret : OpenReturn pid s e after) :
    let amount := (product s).toNat
    amount ≤ (s.readU64 (entry s 2+152)).toNat ∧
    (after.readU64 (entry s 2+152)).toNat = (s.readU64 (entry s 2+152)).toNat - amount ∧
    (after.readU64 (entry s 3+152)).toNat = (s.readU64 (entry s 3+152)).toNat + amount := by
  obtain ⟨src,cover,dst⟩ := initial_balances hm full v
  have read (i : Nat) (hi : i < 8) := record_word ret.inputs
    (show InRegion (entry s i) from (hm.laid.2 _ (Nat.le_of_lt (full i hi).1)).1) 152 (by decide)
  exact ⟨cover,(congrArg UInt64.toNat (read 2 (by decide))).trans src,
    (congrArg UInt64.toNat (read 3 (by decide))).trans dst⟩

theorem farm_word (hm : Machine s pid) (full : ∀ i < 8, Full s i) (v : FundedAt s e after f r)
    (ret : OpenReturn pid s e after) (o : UInt64) (sm : o.toNat ≤ 232) :
    after.readU64 (entry s 0+o) = (initialized s e).readU64 (entry s 0+o) := by
  let x := Funding.packet s e
  have fr (i : Nat) (hi : i < 8) (pos : 0 < i) : Far (entry s 0+o) 8 (entry s i+152) 8 := by
    have gap := entry_apart hm.laid pos (Nat.le_of_lt (full i hi).1) (full 0 (by decide))
    rw [entry_zero] at gap ⊢
    change 0x400000008 + _ + 10336 ≤ _ at gap
    have up : (entry s i).toNat + 2^24 < 2^64 := (hm.laid.2 _ (Nat.le_of_lt (full i hi).1)).1.2
    unfold Far
    simp only [UInt64.toNat_add,UInt64.reduceToNat]
    exact ⟨Or.inl (by omega),by omega,by omega⟩
  have rg : InRegion (entry s 0) := (hm.laid.2 _ (Nat.zero_le _)).1
  exact (record_word ret.inputs rg o (by omega)).trans ((frame_word v.paid.effect
    (fr 2 (by decide) (by decide)) (fr 3 (by decide) (by decide))).trans
    (record_word (image_agrees x.base (Funding.writesInvokeFrame x) rfl) rg o (by omega)))

end FarmAudit.Guard.Opening
