import FarmAudit.OpenFunderGuard
namespace FarmAudit.Guard.Opening
open LeanSVM Spec Spec.Built Spec.Farm FarmSafety Parser LeanFarms

structure Funding (s : SvmState) (c : Chain) : Prop where
  signer : Signed s (keyAt s (entry s 1))
  owner : tokenOwner (chainAccount s c 2) = keyAt s (entry s 1)
  size : 165 ≤ (chainAccount s c 2).len
  authorityFlag : s.readU8 (entry s 5+1) = 0
  program : IsTokenProgram (keyAt s (entry s 6))
  mint : Mint2022Ok (chainAccount s c 4).data (chainAccount s c 4).len

theorem loaded_funding (hm : Machine s pid) (ld : Loads c s) (full : ∀ i < 8, Full s i)
    (agree : InputAgrees s e) (w : FunderWire s e) : Funding s c := by
  have reg (i : Nat) (hi : i < 8) : InRegion (entry s i) := (hm.laid.2 i (Nat.le_of_lt (full i hi).1)).1
  obtain ⟨signed_,length,owner,auth,program,mint⟩ := w
  rw [input_flag agree (reg 1 (by decide)) 1 (by decide)] at signed_
  rw [input_flag agree (reg 5 (by decide)) 1 (by decide)] at auth
  rw [input_word agree (reg 2 (by decide)) 80 (by decide)] at length
  have sz := UInt64.le_iff_toNat_le.mp length
  have eqKeys : Kit.key e (entry s 1+8) = Kit.key e (entry s 2+120) := by
    simpa only [keyEqB,Bool.and_eq_true,beq_iff_eq,Kit.key,Prod.mk.injEq,and_assoc] using owner
  have bytes := key_eq_iff.mp eqKeys
  rw [input_key_bytes agree (reg 1 (by decide)) 8 (by decide)] at bytes
  have right : Kit.bytesAt e.mem (entry s 2+120) 32 = Kit.bytesAt s.mem (entry s 2+120) 32 := by
    apply bytesAt_eq_iff.mpr
    intro j hj
    rw [UInt64.add_assoc]
    apply input_flag agree (reg 2 (by decide))
    rw [UInt64.toNat_add,UInt64.toNat_ofNat']; change (120 + j % 2^64) % 2^64 ≤ 200; omega
  rw [right] at bytes
  refine ⟨⟨1,full 1 (by decide),signed_,rfl⟩,?_,?_,auth,?_,?_⟩
  · unfold tokenOwner
    rw [ld_key ld (full 2 (by decide)) 32 (by change 32+32 ≤ _; change 165 ≤ _ at sz; omega),UInt64.add_assoc]
    exact bytes.symm
  · rwa [ld_len ld (full 2 (by decide))]
  · change _ ∨ _ at program
    have key : Kit.key e (entry s 6+8) = Kit.key s (entry s 6+8) :=
      key_eq_iff.mpr (input_key_bytes agree (reg 6 (by decide)) 8 (by decide))
    rw [key] at program
    exact program.imp tokenProgram_key_iff.mp token2022_key_iff.mp
  · have size := ld_len ld (full 4 (by decide))
    rw [input_word agree (reg 4 (by decide)) 80 (by decide),←size] at mint
    apply Mint2022Ok.congr _ mint
    intro j hj
    apply Eq.trans _ ((ld 4 (full 4 (by decide))).2.2 j hj).symm
    apply agree
    rw [size] at hj
    have hlt := UInt64.lt_iff_toNat_lt.mp hj
    have bounded := entry_len hm.laid (full 4 (by decide))
    obtain ⟨lo,hi⟩ := reg 4 (by decide)
    rw [UInt64.toNat_add,UInt64.toNat_add]
    change 0x400000000 ≤ (((entry s 4).toNat+88)%(2^64)+j.toNat)%(2^64)
    omega

private theorem funding_of_tail (hm : Machine s pid) (ld : Loads c s) (full : ∀ i < 8, Full s i)
    (tail : AfterFunder s after) : Funding s c := by
  obtain ⟨_,_,_,_,agree,w,_⟩ := tail
  exact loaded_funding hm ld full agree w

theorem open_funding_from_entry (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 0)
    (ok : (ofBuild lean_farms).run s after) : Funding s c ∧ AfterFunder s after := by
  obtain ⟨full,op,wire,len,_,_,_,abi,tail⟩ := classify_success s hm.laid ok
  rw [tag] at wire
  cases op with
  | stake | claim | exit => contradiction
  | openFarm =>
    have next := open_funder (checked_accounts hm ld full len abi tail).2.2
    exact ⟨funding_of_tail hm ld full next,next⟩

def PreservesOpenFunding : Prop :=
  ∀ {pid c c' s after}, Inv pid c → Machine s pid → (ofBuild lean_farms).on s →
    Loads c s → Stores c s after c' → Lamports c s after c' → (∀ i < 8, Full s i) →
    s.mem (dataPtr s) = FarmOp.openFarm.tag → dataLen s = FarmOp.openFarm.length →
    OldOrFresh .openFarm c s pid → Funding s c → AfterFunder s after → Inv pid c'

theorem p4_after_funding (ho : PreservesOpenFunding) (hs : PreservesBody .stake) :
    P4 (ofBuild lean_farms) adapter := by
  apply Exit.p4_after_exit _ hs
  intro pid c c' s after inv hm image ld st lam full tag len hdr _ rem _
  have next := open_funder rem
  exact ho inv hm image ld st lam full tag len hdr (funding_of_tail hm ld full next) next

end FarmAudit.Guard.Opening
