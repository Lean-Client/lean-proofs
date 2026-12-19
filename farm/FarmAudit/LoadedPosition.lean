import FarmAudit.ClaimIdentity
import FarmAudit.ExitIdentity
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser

def InputsCertified (pid : Key) (c : Chain) (s : SvmState) : Prop :=
  let k := fun i => keyAt s (entry s i)
  IsPos LeanFarms.adapter pid c (k 1) ∧ farmOf LeanFarms.adapter c (k 1) = k 0 ∧
    ownerOf LeanFarms.adapter c (k 1) = k 2 ∧ Signed s (k 2) ∧
    s.readU8 (entry s 1+2) ≠ 0 ∧
    (k 7 = tokenProgramId ∨ k 7 = token2022ProgramId) ∧
    Mint2022Ok (c (k 5)).data (c (k 5)).len

theorem load_position_inputs (hm : Machine s pid) (ld : Loads c s) (full : ∀ i < 8, Full s i)
    (len : dataLen s = 1) (farm : IsFarm LeanFarms.adapter pid c (keyAt s (entry s 0)))
    (ag : InputAgrees s e) (tok : TokenOK e (entry s 7) (entry s 5))
    (pos : LeanFarms.PosOk e (entry s 1) (entry s 0) (entry s 2) (dataPtr s+dataLen s)) :
    InputsCertified pid c s := by
  have reg (i : Nat) (hi : i < 8) : InRegion (entry s i) := (hm.laid.2 _ (Nat.le_of_lt (full i hi).1)).1
  have copy {base : UInt64} (rg : InRegion base) (off : UInt64) (n : off.toNat ≤ 160) :
      e.readU8 (base+off) = s.readU8 (base+off) := by
    apply ag
    obtain ⟨lo,hi⟩ := rg
    rw [UInt64.toNat_add]; omega
  have word (i : Nat) (hi : i < 8) (off : UInt64) (small : off.toNat ≤ 136) :
      e.readU64 (entry s i+off) = s.readU64 (entry s i+off) := by
    apply Kit.readU64_congr
    intro j hj
    rw [UInt64.add_assoc]
    apply copy (reg i hi)
    have tiny := UInt64.lt_iff_toNat_lt.mp hj
    change j.toNat < 8 at tiny
    rw [UInt64.toNat_add]; omega
  have key {base : UInt64} (rg : InRegion base) (off : UInt64) (small : off.toNat ≤ 128) :
      Kit.key e (base+off) = Kit.key s (base+off) := by
    apply LeanFarms.key_eq_iff.mpr
    apply LeanFarms.bytesAt_eq_iff.mpr
    intro j hj
    rw [UInt64.add_assoc]
    apply copy rg
    rw [UInt64.toNat_add,UInt64.toNat_ofNat']; omega
  have last : InRegion (entry s (count s)) := (hm.laid.2 _ (Nat.le_refl _)).1
  have pp : dataPtr s + dataLen s = entry s (count s)+9 := by rw [len]; unfold dataPtr; rw [UInt64.add_assoc]; rfl
  obtain ⟨⟨w,pk,l⟩,magic,fk,uk,sign⟩ := pos
  rw [pp,key last 9 (by decide),key (reg 1 (by decide)) 40 (by decide)] at pk
  rw [copy (reg 1 (by decide)) 2 (by decide)] at w
  rw [copy (reg 2 (by decide)) 1 (by decide)] at sign
  rw [word 1 (by decide) 80 (by decide)] at l
  rw [word 1 (by decide) 88 (by decide)] at magic
  rw [key (reg 0 (by decide)) 8 (by decide),key (reg 1 (by decide)) 96 (by decide)] at fk
  rw [key (reg 2 (by decide)) 8 (by decide),key (reg 1 (by decide)) 128 (by decide)] at uk
  obtain ⟨rec,ff,uu,sg⟩ := LeanFarms.pos_of_ok hm ld (full 1 (by decide)) (full 2 (by decide))
    (i := 0) ⟨⟨w,pp ▸ pk,l⟩,magic,fk,uk,sign⟩
  have matchFarm : farmOf LeanFarms.adapter c (keyAt s (entry s 1)) = keyAt s (entry s 0) := ff
  refine ⟨⟨rec.1,rec.2.1,rec.2.2,matchFarm ▸ farm⟩,ff,uu,sg,w,?_,?_⟩
  · obtain ⟨id,_⟩ := tok
    change _ ∨ _ at id
    rw [key (reg 7 (by decide)) 8 (by decide)] at id
    exact id.imp LeanFarms.tokenProgram_key_iff.mp LeanFarms.token2022_key_iff.mp
  · have mint := tok.2
    have ldlen := LeanFarms.ld_len ld (full 5 (by decide))
    rw [word 5 (by decide) 80 (by decide),←ldlen] at mint
    apply LeanFarms.Mint2022Ok.congr _ mint
    intro j hj
    have data := (ld 5 (full 5 (by decide))).2.2 j hj
    apply Eq.trans _ data.symm
    apply ag
    rw [ldlen] at hj
    have hlt := UInt64.lt_iff_toNat_lt.mp hj
    have bounded := LeanFarms.entry_len hm.laid (full 5 (by decide))
    obtain ⟨lo,hi⟩ := reg 5 (by decide)
    rw [UInt64.toNat_add,UInt64.toNat_add]
    change 0x400000000 ≤ (((entry s 5).toNat+88)%(2^64)+j.toNat)%(2^64)
    omega
end FarmAudit.Guard
