import FarmAudit.SignerSeeds
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

private theorem key_far (machine : Machine s pid) (fi : Full s i) (fj : Full s j)
    (k : Nat) (hk : k < 32) (off : UInt64) (hlo : 160 ≤ off.toNat) (hhi : off.toNat ≤ 224) :
    Far (entry s i+8+UInt64.ofNat k) 1 (entry s j+off) 8 := by
  have rgi : InRegion (entry s i) := (machine.laid.2 i (Nat.le_of_lt fi.1)).1
  obtain ⟨_,mi⟩ := rgi
  have rgj : InRegion (entry s j) := (machine.laid.2 j (Nat.le_of_lt fj.1)).1
  obtain ⟨_,mj⟩ := rgj
  have gap : i = j ∨ (entry s i).toNat + 10336 ≤ (entry s j).toNat ∨
      (entry s j).toNat + 10336 ≤ (entry s i).toNat := by
    by_cases eq : i = j
    · exact Or.inl eq
    · by_cases lt : i < j
      · have := LeanFarms.entry_apart machine.laid lt (Nat.le_of_lt fj.1) fi
        exact Or.inr (Or.inl (by omega))
      · have := LeanFarms.entry_apart machine.laid (i := j) (j := i) (by omega) (Nat.le_of_lt fi.1) fj
        exact Or.inr (Or.inr (by omega))
  unfold Far
  simp only [UInt64.toNat_add,UInt64.toNat_ofNat',show (8 : UInt64).toNat = 8 by decide]
  rcases gap with eq | ha | hb
  · subst j; exact ⟨Or.inl (by omega),by omega,by omega⟩
  · exact ⟨Or.inl (by omega),by omega,by omega⟩
  · exact ⟨Or.inr (by omega),by omega,by omega⟩

theorem packet_key (machine : Machine s pid) (call : ExitCall LeanFarms.adapter pid c s p d)
    (done : StakeWritten s m) (i : Nat) (hi : i < 8) :
    let x : ExitPacket := ⟨s,m.env⟩
    Kit.bytesAt x.cpiState.mem (x.account i+8) 32 = keyAt s (entry s i) := by
  let x : ExitPacket := ⟨s,m.env⟩
  obtain ⟨t,agree,_,_,_,effect⟩ := done.saved
  have staged := image_agrees x.base (writesInvokeFrame x) rfl
  have full : Full s i := call.full i hi
  have rg : InRegion (entry s i) := (machine.laid.2 i (Nat.le_of_lt full.1)).1
  have baseKey : Kit.bytesAt m.env.mem (entry s i + 8) 32 = keyAt s (entry s i) := by
    apply LeanFarms.bytesAt_eq_iff.mpr
    intro k hk
    have bound : 0x400000000 ≤ (entry s i + 8 + UInt64.ofNat k).toNat := by
      obtain ⟨lo,up⟩ := rg
      simp only [UInt64.toNat_add,UInt64.toNat_ofNat',show (8 : UInt64).toNat = 8 by decide]
      omega
    change m.env.readU8 (entry s i + 8 + UInt64.ofNat k) = _
    rw [effect,r8_w64_far (key_far machine full (call.full 1 (by decide)) k hk 160 (by decide) (by decide)),
      r8_w64_far (key_far machine full (call.full 0 (by decide)) k hk 224 (by decide) (by decide))]
    exact agree _ bound
  exact (input_key_bytes (base := entry s i) staged rg 8 (by decide)).trans baseKey

theorem packet_authority (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) (inv : LeanFarms.Inv pid c) (done : StakeWritten s m) :
    let x : ExitPacket := ⟨s,m.env⟩
    Kit.Derived x.cpiState.mem x.invocation pid (Kit.bytesAt x.cpiState.mem (x.account 6+8) 32) := by
  let x : ExitPacket := ⟨s,m.env⟩
  change ∃ g ∈ Kit.decodeSeeds x.cpiState.mem x.invocation.seedsPtr x.invocation.seedsLen.toNat, _
  rw [decoded_seeds,packet_key machine call done 6 (by decide),packet_key machine call done 0 (by decide)]
  refine ⟨_,List.mem_cons_self,?_⟩
  obtain ⟨a,derive,authority,_⟩ := (inv.farm (farmOf LeanFarms.adapter c p) call.pos.2.2.2.2).auth
  have farm : keyAt s (entry s 0) = farmOf LeanFarms.adapter c p := call.farm
  have authKey : keyAt s (entry s 6) = a := call.auth.trans authority
  have fl := (loaded_header call loads (e := s) (fun _ _ => rfl)).1
  have byte := LeanFarms.ld_u8 loads (call.full 0 (by decide)) 8 (by rw [fl]; decide)
  change (c (keyAt s (entry s 0))).u8 8 = s.mem (entry s 0 + 88 + 8) at byte
  rw [farm,UInt64.add_assoc] at byte
  change Kit.createProgramAddress [Kit.tagBytes LeanFarms.tagAuth,keyAt s (entry s 0),⟨#[x.bump]⟩] pid = _
  have bump : x.bump = (c (farmOf LeanFarms.adapter c p)).u8 8 := byte.symm
  rw [farm,bump,authKey]; exact derive
end FarmAudit
