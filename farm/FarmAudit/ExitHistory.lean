import FarmAudit.ExitFootprint
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety
open LeanFarms

private theorem field_pair {c c' : Chain} (loads : Loads c s) (store : Stores c s after c')
    (fi : Full s i) (preserved : SameExcept (chainAccount s c' i) (chainAccount s c i) rs)
    (off addr : UInt64) (eq : 88+off=addr) (size : off.toNat+8 ≤ (chainAccount s c i).len.toNat) :
    (chainAccount s c i).u64 off = s.readU64 (entry s i+addr) ∧
    (chainAccount s c' i).u64 off = after.readU64 (entry s i+addr) := by
  have h := ld_u64 loads fi off (by rw [← ld_len loads fi]; exact size)
  have h' := st_u64 store fi off (by rw [← st_len store fi]; exact preserved.2.1 ▸ size)
  rw [UInt64.add_assoc,eq] at h h'
  exact ⟨h,h'⟩

/-- Reconstruct the standard abstract Exit transition from the observed build run and its writes. -/
theorem lift_observed_exit (machine : Machine s pid) (loads : Loads c s) (store : Stores c s after c')
    (call : ExitCall adapter pid c s p d) (facts : PrincipalFacts pid c p)
    (sign : ∀ k, sg k ↔ Signed s k) (delta : ExitDelta s after) :
    ExitStep pid sg c c' (farmOf adapter c p) p (ownerOf adapter c p) d (vaultOf c p)
      (tokenOwner (c (vaultOf c p))) := by
  have hl := machine.laid
  have hF : ∀ i < 8, Full s i := call.full
  let k := fun i => keyAt s (entry s i)
  have fId : k 0 = farmOf adapter c p := call.farm
  have pId : k 1 = p := call.pos.1
  have dId : k 3 = d := call.dest
  have vId : k 4 = vaultOf c p := call.vault
  have uId : k 2 = ownerOf adapter c p := call.owner.1
  have get (i : Nat) (fi : Full s i) (rs : List (Nat × Nat))
      (hw : ∀ w ∈ exitWrites s, Hw s i rs w) : SameExcept (c' (k i)) (c (k i)) rs :=
    sameExcept_of_frame hl (by decide : (0x400000000 : UInt64).toNat ≤ 0x400000000)
      delta.frame loads store fi hw
  have farm := get 0 (hF 0 (by decide)) [(136,8)] (by unfold exitWrites; hw_tac)
  have pos := get 1 (hF 1 (by decide)) [(72,8)] (by unfold exitWrites; hw_tac)
  have src := get 4 (hF 4 (by decide)) [(64,8)] (by unfold exitWrites; hw_tac)
  have dst := get 3 (hF 3 (by decide)) [(64,8)] (by unfold exitWrites; hw_tac)
  have fl : (c (k 0)).len = 152 := fId ▸ call.pos.2.2.2.2.2.1
  have pl : (c (k 1)).len = 104 := pId ▸ call.pos.2.2.1
  have sl : 165 ≤ (c (k 4)).len.toNat := vId ▸ (LeanFarms.Plain.le call.vaultLive.1).1
  have dl : 165 ≤ (c (k 3)).len.toNat := dId ▸ (LeanFarms.Plain.le call.destToken.2.1).1
  obtain ⟨tb,ta⟩ := field_pair loads store (hF 0 (by decide)) farm 136 224 rfl (by change _ ≤ (c (k 0)).len.toNat; rw [fl]; decide)
  obtain ⟨pb,pa⟩ := field_pair loads store (hF 1 (by decide)) pos 72 160 rfl (by change _ ≤ (c (k 1)).len.toNat; rw [pl]; decide)
  obtain ⟨sb,sa⟩ := field_pair loads store (hF 4 (by decide)) src 64 152 rfl (Nat.le_trans (by decide) sl)
  obtain ⟨db,da⟩ := field_pair loads store (hF 3 (by decide)) dst 64 152 rfl (Nat.le_trans (by decide) dl)
  have rew (c₁ : Chain) (i : Nat) {j : Key} (h : k i = j) : chainAccount s c₁ i = c₁ j := congrArg c₁ h
  rw [rew c 0 fId] at tb; rw [rew c' 0 fId] at ta
  rw [rew c 1 pId] at pb; rw [rew c' 1 pId] at pa
  rw [rew c 4 vId] at sb; rw [rew c' 4 vId] at sa
  rw [rew c 3 dId] at db; rw [rew c' 3 dId] at da
  rw [vId] at src; rw [dId] at dst; rw [pId] at pos; rw [fId] at farm
  have ne (i j : Nat) (a : i < 8) (b : j < 8) (h : i ≠ j) : k i ≠ k j := key_ne machine (hF i a) (hF j b) h
  have mv : TokMove c c' (vaultOf c p) d (tokenOwner (c (vaultOf c p))) ((c p).u64 72).toNat := by
    refine ⟨vId ▸ dId ▸ ne 4 3 (by decide) (by decide) (by decide),src,dst,fun _ => ⟨facts.balance,?_⟩,
      fun _ => ?_,fun _ _ => call.destToken.2.2.2.2.1.symm,fun _ => rfl⟩
    · unfold tokenAmount; rw [sa,sb,pb]; exact delta.debit
    · unfold tokenAmount; rw [da,db,pb]; exact delta.credit
  refine ⟨call.pos.2.2.2.2,⟨call.pos.2.1,call.pos.2.2.1,call.pos.2.2.2.1⟩,rfl,rfl,
    (sign _).mpr ⟨2,hF 2 (by decide),call.owner.2,uId⟩,rfl,?_,UInt64.le_iff_toNat_le.mpr (dId ▸ dl),
    UInt64.le_iff_toNat_le.mp facts.total,farm,?_,pos,pa.trans delta.zero,mv,fun _ => facts.authority,?_⟩
  · rw [← vId,← fId,← dId,← pId]
    exact ⟨ne 0 1 (by decide) (by decide) (by decide), ne 0 3 (by decide) (by decide) (by decide),
      ne 0 4 (by decide) (by decide) (by decide),ne 1 3 (by decide) (by decide) (by decide),ne 1 4 (by decide) (by decide) (by decide)⟩
  · rw [ta,tb,pb,delta.total,UInt64.toNat_sub_of_le]
    rw [← tb,← pb]; exact facts.total
  · intro addr hf hp hd hv
    by_cases inside : ∃ i, Full s i ∧ k i = addr
    · obtain ⟨i,fi,rfl⟩ := inside
      have h0 : i ≠ 0 := fun h => hf (h ▸ fId)
      have h1 : i ≠ 1 := fun h => hp (h ▸ pId)
      have h3 : i ≠ 3 := fun h => hd (h ▸ dId)
      have h4 : i ≠ 4 := fun h => hv (h ▸ vId)
      exact (get i fi [] (by unfold exitWrites; hw_tac)).same
    · rw [store.2 addr (fun i hi eq => inside ⟨i,hi,eq⟩)]; exact Account.Same.refl _
end FarmAudit
