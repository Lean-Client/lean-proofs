import FarmAudit.ExitObservedEvidence
namespace FarmAudit.Guard.Exit
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

abbrev StepAt (s : SvmState) (pid : Key) (c c' : Chain) :=
  ExitStep pid (Signed s) c c' (keyAt s (entry s 0)) (keyAt s (entry s 1)) (keyAt s (entry s 2))
    (keyAt s (entry s 3)) (keyAt s (entry s 4)) (keyAt s (entry s 6))

theorem lift_after_checks (hm : Machine s pid) (hload : Loads c s) (hstore : Stores c s after c')
    (hF : ∀ i < 8, Full s i) (hdr : OldOrFresh .exit c s pid) (va : VaultAccounts .exit c s)
    (facts : InputsCertified pid c s) (tail : IdentityTail .exit s after) : StepAt s pid c c' := by
  have hd := exit_evidence hm hload hF facts tail
  obtain ⟨hp,hpf,hpo,hsig,_⟩ := facts
  have hpos : IsPosRec pid c (keyAt s (entry s 1)) := ⟨hp.1,hp.2.1,hp.2.2.1⟩
  have hfarm : IsFarm adapter pid c (keyAt s (entry s 0)) := hdr.2
  have hl := hm.laid
  have hsp : (0x400000000 : UInt64).toNat ≤ 0x400000000 := by decide
  have hf := hd.delta.frame
  unfold exitWrites at hf
  have f' : SameExcept (c' (keyAt s (entry s 0))) (c (keyAt s (entry s 0))) [(136, 8)] :=
    sameExcept_of_frame hl hsp hf hload hstore (hF 0 (by decide)) (by hw_tac)
  have p' : SameExcept (c' (keyAt s (entry s 1))) (c (keyAt s (entry s 1))) [(72, 8)] :=
    sameExcept_of_frame hl hsp hf hload hstore (hF 1 (by decide)) (by hw_tac)
  have lf : (s.readU64 (entry s 0 + 80)).toNat = 152 := by rw [← ld_len hload (hF 0 (by decide)), hfarm.2.1]; rfl
  have lf' : (after.readU64 (entry s 0 + 80)).toNat = 152 := by
    rw [← st_len hstore (hF 0 (by decide)), f'.2.1, hfarm.2.1]; rfl
  have lp : (s.readU64 (entry s 1 + 80)).toNat = 104 := by rw [← ld_len hload (hF 1 (by decide)), hpos.2.1]; rfl
  have lp' : (after.readU64 (entry s 1 + 80)).toNat = 104 := by
    rw [← st_len hstore (hF 1 (by decide)), p'.2.1, hpos.2.1]; rfl
  have a224 : entry s 0 + 88 + 136 = entry s 0 + 224 := by rw [UInt64.add_assoc]; rfl
  have a160 : entry s 1 + 88 + 72 = entry s 1 + 160 := by rw [UInt64.add_assoc]; rfl
  have a96 : entry s 0 + 88 + 8 = entry s 0 + 96 := by rw [UInt64.add_assoc]; rfl
  have tot : (c (keyAt s (entry s 0))).u64 136 = s.readU64 (entry s 0 + 224) := by
    rw [ld_u64 hload (hF 0 (by decide)) 136 (by rw [lf]; decide), a224]
  have amt : (c (keyAt s (entry s 1))).u64 72 = s.readU64 (entry s 1 + 160) := by
    rw [ld_u64 hload (hF 1 (by decide)) 72 (by rw [lp]; decide), a160]
  refine ⟨hfarm, hpos, hpf, hpo, hsig, va.1,
    ⟨key_ne hm (hF 0 (by decide)) (hF 1 (by decide)) (by decide), key_ne hm (hF 0 (by decide)) (hF 3 (by decide)) (by decide),
      key_ne hm (hF 0 (by decide)) (hF 4 (by decide)) (by decide), key_ne hm (hF 1 (by decide)) (hF 3 (by decide)) (by decide),
      key_ne hm (hF 1 (by decide)) (hF 4 (by decide)) (by decide)⟩, va.2,
    ?_, f', ?_, p', ?_, ?_, fun hns => ?_, fun k h1 h2 h3 h4 => ?_⟩
  · rw [tot, amt]; exact UInt64.le_iff_toNat_le.mp hd.bound
  · rw [st_u64 hstore (hF 0 (by decide)) 136 (by rw [lf']; decide), a224, tot, amt]; rw [hd.delta.total,UInt64.toNat_sub_of_le _ _ hd.bound]
  · rw [st_u64 hstore (hF 1 (by decide)) 72 (by rw [lp']; decide), a160]; exact hd.delta.zero
  · rw [amt]
    exact tokMove_of_moved hm hsp hf hload hstore (hF 4 (by decide)) (hF 3 (by decide)) (hF 6 (by decide)) (by decide)
      hd.move (by hw_tac) (by hw_tac)
  · rw [ld_u8 hload (hF 0 (by decide)) 8 (by rw [lf]; decide), a96]
    exact hd.pda hns
  · by_cases hk : ∃ i, Full s i ∧ keyAt s (entry s i) = k
    · obtain ⟨i, hi, rfl⟩ := hk
      have n0 : i ≠ 0 := fun e => h1 (e ▸ rfl)
      have n1 : i ≠ 1 := fun e => h2 (e ▸ rfl)
      have n3 : i ≠ 3 := fun e => h3 (e ▸ rfl)
      have n4 : i ≠ 4 := fun e => h4 (e ▸ rfl)
      exact (sameExcept_of_frame hl hsp hf hload hstore hi (rs := []) (by hw_tac)).same
    · rw [hstore.2 k (fun i hi e => hk ⟨i, hi, e⟩)]; exact Account.Same.refl _


/-- Actual entry-to-chain refinement for any successful tag-3 execution. -/
theorem elf_exit_step (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 3)
    (ok : (ofBuild lean_farms).run s after) (st : Stores c s after c') : StepAt s pid c c' := by
  obtain ⟨full,op,wire,len,_,_,path,abi,tail⟩ := classify_success s hm.laid ok
  rw [tag] at wire
  cases op with
  | openFarm | stake | claim => contradiction
  | exit =>
    obtain ⟨hdr,vault,_⟩ := checked_accounts hm ld full len abi tail
    obtain ⟨facts,id⟩ := advance_identity (Or.inr rfl) hm ld full len path abi tail
    exact lift_after_checks hm ld st full hdr (vault (by decide)) facts id

theorem elf_exit_preserves_inv (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 3)
    (ok : (ofBuild lean_farms).run s after) (st : Stores c s after c') (inv : Inv pid c) : Inv pid c' :=
  inv_exit inv (elf_exit_step hm ld tag ok st)

/-- P4 now requires preservation only at Open and Stake. -/
theorem p4_after_exit (ho : PreservesBody .openFarm) (hs : PreservesBody .stake) :
    P4 (ofBuild lean_farms) adapter := by
  apply Pay.Invoke.p4_after_claim ho hs
  intro pid c c' s after inv hm _ ld st _ full _ _ hdr vault facts id _
  exact inv_exit inv (lift_after_checks hm ld st full hdr vault facts id)

end FarmAudit.Guard.Exit
