import FarmAudit.StakePositionReturn

namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

def PositionAccount (pid : Key) (s : SvmState) (c : Chain) (fresh : Bool) : Prop :=
  let k := fun i => keyAt s (entry s i)
  let a := c (k 1)
  (s.readU8 (entry s 1+2) ≠ 0) ∧ Signed s (k 2) ∧ a.owner = pid ∧ a.len = 104 ∧
    if fresh then a.u64 0 = 0 ∧ Signed s (k 1)
    else IsPos adapter pid c (k 1) ∧ farmOf adapter c (k 1) = k 0 ∧ ownerOf adapter c (k 1) = k 2

theorem position_account (hm : Machine s pid) (ld : Loads c s) (full : ∀ i < 8, Full s i)
    (len : dataLen s = 9) (farm : IsFarm adapter pid c (keyAt s (entry s 0)))
    (ag : InputAgrees s e) (branch : PositionBranch s e fresh) : PositionAccount pid s c fresh := by
  have reg (i : Nat) (hi : i < 8) : InRegion (entry s i) := (hm.laid.2 _ (Nat.le_of_lt (full i hi).1)).1
  have key {base : UInt64} (rg : InRegion base) (off : UInt64) (small : off.toNat ≤ 128) :
      Kit.key e (base+off) = Kit.key s (base+off) := by
    apply key_eq_iff.mpr; apply bytesAt_eq_iff.mpr; intro j hj
    rw [UInt64.add_assoc]
    apply input_flag ag rg
    rw [UInt64.toNat_add,UInt64.toNat_ofNat']; omega
  have magicWord : e.readU64 (entry s 1+88) = s.readU64 (entry s 1+88) := by
    apply Kit.readU64_congr
    intro j hj
    rw [UInt64.add_assoc]
    apply input_flag ag (reg 1 (by decide))
    have lt := UInt64.lt_iff_toNat_lt.mp hj
    simp only [UInt64.toNat_add,UInt64.reduceToNat]; change j.toNat < 8 at lt; omega
  have last : InRegion (entry s (count s)) := (hm.laid.2 _ (Nat.le_refl _)).1
  have pp : dataPtr s+dataLen s = entry s (count s)+17 := by rw [len]; unfold dataPtr; rw [UInt64.add_assoc]; rfl
  have header : PosAccountOk e (entry s 1) (dataPtr s+dataLen s) := by cases fresh <;> exact branch.1
  obtain ⟨w,pk,l⟩ := header
  rw [pp,key last 17 (by decide),key (reg 1 (by decide)) 40 (by decide)] at pk
  rw [input_flag ag (reg 1 (by decide)) 2 (by decide)] at w
  rw [input_word ag (reg 1 (by decide)) 80 (by decide)] at l
  have aOwner := owner_pid hm ld (full 1 (by decide)) (pp ▸ pk)
  have aLen := (ld_len ld (full 1 (by decide))).trans l
  cases fresh
  · obtain ⟨_,magic,ff,uu,sg⟩ := branch
    rw [magicWord] at magic
    rw [key (reg 0 (by decide)) 8 (by decide),key (reg 1 (by decide)) 96 (by decide)] at ff
    rw [key (reg 2 (by decide)) 8 (by decide),key (reg 1 (by decide)) 128 (by decide)] at uu
    rw [input_flag ag (reg 2 (by decide)) 1 (by decide)] at sg
    obtain ⟨rec,ff,uu,signed_⟩ := pos_of_ok hm ld (i := 0) (full 1 (by decide)) (full 2 (by decide))
      ⟨⟨w,pp ▸ pk,l⟩,magic,ff,uu,sg⟩
    have link : farmOf adapter c (keyAt s (entry s 1)) = keyAt s (entry s 0) := ff
    exact ⟨w,signed_,aOwner,aLen,⟨rec.1,rec.2.1,rec.2.2,link ▸ farm⟩,ff,uu⟩
  · obtain ⟨_,magic,ps,us⟩ := branch
    rw [magicWord] at magic
    rw [input_flag ag (reg 1 (by decide)) 1 (by decide)] at ps
    rw [input_flag ag (reg 2 (by decide)) 1 (by decide)] at us
    refine ⟨w,⟨2,full 2 (by decide),us,rfl⟩,aOwner,aLen,?_,⟨1,full 1 (by decide),ps,rfl⟩⟩
    rw [ld_u64 ld (full 1 (by decide)) 0 (by rw [l]; decide),UInt64.add_zero]; exact magic

end FarmAudit.Guard.Staking
