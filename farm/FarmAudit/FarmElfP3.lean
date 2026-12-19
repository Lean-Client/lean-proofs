import FarmAudit.FarmElfSteps
namespace FarmAudit
open LeanSVM Kit Spec.Built FarmSafety LeanFarms

theorem elf_p3 : P3 (ofBuild lean_farms) adapter := by
  intro pid c hr v slot ps hn hps
  have hi := elf_reach hr
  have hps' : ∀ p ∈ ps, PosAcc pid (c p) ∧ FarmAcc pid (c ((c p).key 8)) := fun p hp => isPos_iff.mp (hps p hp)
  -- the two parts of a claim
  have e : (ps.map (claimOn adapter c slot v)).sum =
      (ps.map fun p => if (c ((c p).key 8)).key 16 = v then qAmt (c p) else 0).sum +
      (ps.map fun p => if (c ((c p).key 8)).key 48 = v then adapter.owed (c ((c p).key 8)) (c p) slot else 0).sum :=
    sum_map_add _ _ ps
  rw [e, sum_map_ite, sum_map_ite]
  have hS : ∀ p ∈ ps.filter (fun p => decide ((c ((c p).key 8)).key 16 = v)),
      IsPosRec pid c p ∧ (c ((c p).key 8)).key 16 = v := fun p hp => by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
    exact ⟨(hps' p h1).1, by simpa using h2⟩
  have hR : ∀ p ∈ ps.filter (fun p => decide ((c ((c p).key 8)).key 48 = v)),
      PosAcc pid (c p) ∧ (c ((c p).key 8)).key 48 = v := fun p hp => by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
    exact ⟨(hps' p h1).1, by simpa using h2⟩
  obtain ⟨fs, hfn, hfs, hsum⟩ := group_owed hi v slot _ _ (Nat.le_refl _) (hn.sublist List.filter_sublist) hR
  have := hi.vault v _ fs (hn.sublist List.filter_sublist) hfn hS (fun g hg => (hfs g hg).1)
  omega
end FarmAudit
