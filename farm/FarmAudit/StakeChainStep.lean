import FarmAudit.StakePrior
import FarmAudit.StakePaidMove
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem chain_step (hm : Machine s pid) (hload : Loads c s) (hstore : Stores c s after c')
    (hF : ∀ i < 8, Full s i) (hdr : OldOrFresh .stake c s pid) (vault : VaultAccounts .stake c s)
    (source : SourceAccounts s c) (p : Paid pid c after ⟨s,e,k,fresh,z,due⟩) :
    StakeStep pid (Signed s) s.slot c c' (keyAt s (entry s 0)) (keyAt s (entry s 1))
      (keyAt s (entry s 2)) (keyAt s (entry s 3)) (keyAt s (entry s 4)) (deposit s).toNat := by
  let x : Ledger := ⟨s,e,k,fresh,z,due⟩
  have hfarm : IsFarm adapter pid c (keyAt s (entry s 0)) := hdr.2
  have hl := hm.laid
  have hsp : (0x400000000 : UInt64).toNat ≤ 0x400000000 := by decide
  have hf := paid_frame x hm hF p
  change LeanFarms.Frame s after 0x400000000 (recordRanges s ++ [(entry s 3+152,8),(entry s 4+152,8)]) at hf
  simp only [recordRanges,List.cons_append,List.nil_append] at hf
  have F0 := hF 0 (by decide); have F1 := hF 1 (by decide); have F2 := hF 2 (by decide)
  have F3 := hF 3 (by decide); have F4 := hF 4 (by decide)
  have f' : SameExcept (c' (keyAt s (entry s 0))) (c (keyAt s (entry s 0))) [(136,8),(128,8),(120,8),(112,8)] :=
    sameExcept_of_frame hl hsp hf hload hstore F0 (by hw_tac)
  have p' : SameExcept (c' (keyAt s (entry s 1))) (c (keyAt s (entry s 1))) [(0,104)] :=
    sameExcept_of_frame hl hsp hf hload hstore F1 (by hw_tac)
  obtain ⟨_,sign,hpo,hpl,pos⟩ := p.position
  change (c (keyAt s (entry s 1))).len = 104 at hpl
  have lf : (s.readU64 (entry s 0+80)).toNat = 152 := by rw [← ld_len hload F0,hfarm.2.1]; rfl
  have lf' : (after.readU64 (entry s 0+80)).toNat = 152 := by rw [← st_len hstore F0,f'.2.1,hfarm.2.1]; rfl
  have lp' : (after.readU64 (entry s 1+80)).toNat = 104 := by rw [← st_len hstore F1,p'.2.1,hpl]; rfl
  have rf (o : UInt64) (bound : o.toNat+8 ≤ 152) : (c (keyAt s (entry s 0))).u64 o = s.readU64 (entry s 0+(88+o)) := by
    rw [ld_u64 hload F0 o (by rw [lf]; exact bound),UInt64.add_assoc]
  have rf' (o : UInt64) (bound : o.toNat+8 ≤ 152) : (c' (keyAt s (entry s 0))).u64 o = after.readU64 (entry s 0+(88+o)) := by
    rw [st_u64 hstore F0 o (by rw [lf']; exact bound),UInt64.add_assoc]
  have rp' (o : UInt64) (bound : o.toNat+8 ≤ 104) : (c' (keyAt s (entry s 1))).u64 o = after.readU64 (entry s 1+(88+o)) := by
    rw [st_u64 hstore F1 o (by rw [lp']; exact bound),UInt64.add_assoc]
  have recs := paid_records x hm hF p
  have hs := sched_eq hload F0 lf s.slot
  have pri := prior_fields p.position hload F1
  have move := moved x hm hload hF p source
  have mint := source.mint
  have allowed : Mint2022Ok (fun i => s.mem (entry s 5+88+i)) (s.readU64 (entry s 5+80)) := by
    rw [← ld_len hload (hF 5 (by decide))]
    exact Mint2022Ok.congr (fun j hj => (hload 5 (hF 5 (by decide))).2.2 j hj) mint
  refine ⟨hfarm,vault.1,sign,hm.keysHeld _ sign,⟨hpo,hpl⟩,?_,
    ⟨key_ne hm F0 F1 (by decide),key_ne hm F0 F3 (by decide),key_ne hm F0 F4 (by decide),key_ne hm F1 F3 (by decide),key_ne hm F1 F4 (by decide)⟩,
    vault.2,f',?_,?_,(sched_carry _ _).symm,?_,⟨⟨p'.1.trans hpo,p'.2.1.trans hpl,?_⟩,?_,?_⟩,?_,?_,?_,
    tokMove_of_moved hm hsp hf hload hstore F3 F4 F2 (by decide) move (by hw_tac) (by hw_tac),
    mintAllowed_of_tok hload F4 (hF 5 (by decide)) move.dstMint allowed,?_⟩
  · cases fresh
    · obtain ⟨old,farm,user⟩ := pos
      exact Or.inr ⟨old.2.2.1,farm,user⟩
    · exact Or.inl pos.1
  · rw [rf' 112 (by decide),hs]
    exact (congrArg UInt64.toNat recs.last).trans (p.date.trans (scheduled_last s))
  · unfold accN; rw [rf' 120 (by decide),rf' 128 (by decide),hs]
    change (after.readU64 (entry s 0+216)).toNat*accS + (after.readU64 (entry s 0+208)).toNat = _
    rw [recs.farmHi,recs.farmLo]; exact p.acc
  · rw [rf' 136 (by decide),rf 136 (by decide)]
    exact (congrArg UInt64.toNat recs.total).trans p.total
  · rw [rp' 0 (by decide)]; exact recs.magic
  · rw [st_key hstore F1 8 (by rw [lp']; decide),UInt64.add_assoc]; exact recs.keys.1
  · rw [st_key hstore F1 40 (by rw [lp']; decide),UInt64.add_assoc]; exact recs.keys.2
  · rw [rp' 72 (by decide),← pri.1]; exact (congrArg UInt64.toNat recs.amount).trans p.stake
  · unfold markN; rw [rp' 80 (by decide),rp' 88 (by decide),hs]
    change (after.readU64 (entry s 1+176)).toNat*accS + (after.readU64 (entry s 1+168)).toNat = _
    rw [recs.markHi,recs.markLo]; exact p.acc
  · rw [rp' 96 (by decide),hs]; exact (congrArg UInt64.toNat recs.pending).trans (p.owed.trans pri.2)
  · intro key nF nP nT nV
    by_cases mention : ∃ i, Full s i ∧ keyAt s (entry s i) = key
    · obtain ⟨i,fi,rfl⟩ := mention
      have n0 : i ≠ 0 := fun eq => nF (eq ▸ rfl)
      have n1 : i ≠ 1 := fun eq => nP (eq ▸ rfl)
      have n3 : i ≠ 3 := fun eq => nT (eq ▸ rfl)
      have n4 : i ≠ 4 := fun eq => nV (eq ▸ rfl)
      exact (sameExcept_of_frame hl hsp hf hload hstore fi (rs := []) (by hw_tac)).same
    · rw [hstore.2 key (fun i hi eq => mention ⟨i,hi,eq⟩)]; exact Account.Same.refl _
end FarmAudit.Guard.Staking
