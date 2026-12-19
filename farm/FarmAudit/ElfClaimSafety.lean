import FarmAudit.ElfClaimStep
import LeanFarms.Safety

namespace FarmAudit.Guard.Pay.Invoke
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

/-- A successful binary Claim preserves the global chain invariant. -/
theorem elf_claim_preserves_inv (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 2)
    (ok : (ofBuild lean_farms).run s after) (st : Stores c s after c') (hi : Inv pid c) : Inv pid c' :=
  inv_claim hi (elf_claim_step hm ld tag ok st)

/-- Held accounts retain custody and mint, including preservation of sealing where present. -/
theorem elf_claim_custody (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 2)
    (ok : (ofBuild lean_farms).run s after) (st : Stores c s after c')
    (hi : Inv pid c) (held : Held pid (c k)) :
    Held pid (c' k) ∧ tokenMint (c' k) = tokenMint (c k) ∧ (Sealed pid (c k) → Sealed pid (c' k)) :=
  step_held hi (.claim (elf_claim_step hm ld tag ok st)) held

private theorem settled (h : ClaimStep pid sg slot c c' f p u t v A) :
    owedTo adapter c' slot p = 0 := by
  have lf : (c' f).len = 152 := h.farm'.2.1.trans h.farm.2.1
  have lp : (c' p).len = 104 := h.pos'.2.1.trans h.pos.2.1
  have k8 : (c' p).key 8 = f := (h.pos'.fkey lp 8).trans h.posFarm
  have eEnd : aEnd (c' f) = aEnd (c f) := by unfold aEnd; rw [h.farm'.f64 lf 96]
  change adapter.owed (c' ((c' p).key 8)) (c' p) slot = 0
  rw [k8, owed_def, sched_idem slot eEnd h.last' h.acc']
  have rew : qRew (c' p) = 0 := by unfold qRew; rw [h.rewards']; rfl
  rw [rew, show qMark (c' p) = _ from h.mark', earnedSpec_self]

/-- The position owes zero in the post-chain at the slot of the successful Claim. -/
theorem elf_claim_settles (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 2)
    (ok : (ofBuild lean_farms).run s after) (st : Stores c s after c') :
    owedTo adapter c' s.slot (keyAt s (entry s 1)) = 0 :=
  settled (elf_claim_step hm ld tag ok st)

/-- A second successful Claim from that post-chain, for the same position and slot,
preserves the balances of its source and destination. The two invocations may have different buffers. -/
theorem elf_repeat_claim_balances (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 2)
    (ok : (ofBuild lean_farms).run s after) (st : Stores c s after c')
    (hm2 : Machine next pid) (ld2 : Loads c' next) (tag2 : next.mem (dataPtr next) = 2)
    (ok2 : (ofBuild lean_farms).run next after2) (st2 : Stores c' next after2 c'')
    (slotEq : next.slot = s.slot) (posEq : keyAt next (entry next 1) = keyAt s (entry s 1)) :
    tokenAmount (chainAccount next c'' 4) = tokenAmount (chainAccount next c' 4) ∧
    tokenAmount (chainAccount next c'' 3) = tokenAmount (chainAccount next c' 3) := by
  obtain ⟨_, debit, credit⟩ := balances_from_entry hm2 ld2 tag2 ok2 st2
  rw [slotEq, posEq, elf_claim_settles hm ld tag ok st, Nat.add_zero] at debit credit
  exact ⟨debit, credit⟩

end FarmAudit.Guard.Pay.Invoke
