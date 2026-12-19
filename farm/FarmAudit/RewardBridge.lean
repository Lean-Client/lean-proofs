import FarmAudit.ExitPrincipal
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety
open LeanFarms in
structure PrincipalFacts (pid : Key) (c : Chain) (p : Key) : Prop where
  total : (c p).u64 72 ≤ (c (farmOf adapter c p)).u64 136
  balance : stakeOf adapter c p ≤ tokenAmount (c (vaultOf c p))
  authority : Kit.createProgramAddress [Kit.tagBytes tagAuth, farmOf adapter c p,
    ⟨#[(c (farmOf adapter c p)).u8 8]⟩] pid = some (tokenOwner (c (vaultOf c p)))

-- Use the range conversion from the pinned source proof in LeanFarms/Exit.lean.
private theorem as_ranges {a b : Account} {rs : List (UInt64 × UInt64)} (h : Except a b rs) :
    LeanFarms.SameExcept a b (rs.map fun r => (r.1.toNat, r.2.toNat)) :=
  ⟨h.1, h.2.1, fun i hi hr => h.2.2 i hi fun r hr' => hr (r.1.toNat, r.2.toNat) (List.mem_map.mpr ⟨r, hr', rfl⟩)⟩

open LeanFarms in
theorem principal_after_rewards (hi : Inv pid c) (same : SameButRewards adapter pid c c₂)
    (pos : IsPos adapter pid c₂ p) : PrincipalFacts pid c₂ p := by
  let f := farmOf adapter c₂ p
  let v := vaultOf c₂ p
  have pos2 : PosAcc pid (c₂ p) := ⟨pos.1,pos.2.1,pos.2.2.1⟩
  have farm2 : FarmAcc pid (c₂ f) := pos.2.2.2
  have lp := pos2.2.1
  have lf := farm2.2.1
  obtain ⟨pc,ep⟩ : PosAcc pid (c p) ∧ SameExcept (c₂ p) (c p) [(80,24)] := by
    obtain ⟨hf,hp,other⟩ := same p
    by_cases old : PosAcc pid (c p)
    · exact ⟨old,as_ranges (hp old)⟩
    · by_cases ofarm : FarmAcc pid (c p)
      · have z := (hf ofarm).2.1; rw [lp,ofarm.2.1] at z; contradiction
      · exact False.elim (old ((other ofarm old) ▸ pos2))
  obtain ⟨fc,ef⟩ : FarmAcc pid (c f) ∧ SameExcept (c₂ f) (c f) [(48,88),(144,8)] := by
    obtain ⟨hf,hp,other⟩ := same f
    by_cases old : FarmAcc pid (c f)
    · exact ⟨old,as_ranges (hf old)⟩
    · by_cases opos : PosAcc pid (c f)
      · have z := (hp opos).2.1; rw [lf,opos.2.1] at z; contradiction
      · exact False.elim (old ((other old opos) ▸ farm2))
  have fkey : (c p).key 8 = f := (ep.fkey lp 8).symm
  have vkey : (c f).key 16 = v := (ef.fkey lf 16).symm
  have fi := hi.farm f fc
  have sealed : Sealed pid (c v) := vkey ▸ fi.svHeld
  have vault : c₂ v = c v := (same v).2.2
    (fun hf => by have hh := sealed.1.le; rw [hf.2.1] at hh; exact absurd hh (by decide))
    (fun hp => by have hh := sealed.1.le; rw [hp.2.1] at hh; exact absurd hh (by decide))
  have posOf : PosOf pid c f p := ⟨pc,fkey⟩
  have a := fi.staked [p] (by simp) (fun q h => by rw [List.mem_singleton.mp h]; exact posOf)
  have b := hi.vault v [p] [] (by simp) List.nodup_nil
    (fun q h => by rw [List.mem_singleton.mp h]; exact ⟨pc,fkey ▸ vkey⟩) (fun _ h => (List.not_mem_nil h).elim)
  obtain ⟨auth,derived,owner,_⟩ := fi.auth
  rw [vkey] at owner
  constructor
  · change (c₂ p).u64 72 ≤ (c₂ f).u64 136
    rw [ep.f64 lp 72,ef.f64 lf 136]
    apply UInt64.le_iff_toNat_le.mpr
    simpa [qAmt,aTotal] using a
  · change ((c₂ p).u64 72).toNat ≤ tokenAmount (c₂ v)
    rw [ep.f64 lp 72,vault]
    simpa [qAmt] using b
  · change Kit.createProgramAddress [_,f,⟨#[(c₂ f).u8 8]⟩] pid = some (tokenOwner (c₂ v))
    rw [ef.f8 lf 8,vault,owner]; exact derived
end FarmAudit
