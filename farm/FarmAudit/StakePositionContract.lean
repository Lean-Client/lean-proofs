import FarmAudit.StakeCheckedPosition
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

structure SourceAccounts (s : SvmState) (c : Chain) : Prop where
  owner : tokenOwner (chainAccount s c 3) = keyAt s (entry s 2)
  token : IsTokenProgram (keyAt s (entry s 7))
  mint : Mint2022Ok (chainAccount s c 5).data (chainAccount s c 5).len

private theorem load_source (hm : Machine s pid) (ld : Loads c s) (full : ∀ i < 8, Full s i)
    (size : 165 ≤ (chainAccount s c 3).len) (ag : InputAgrees s e)
    (eqKeys : Kit.key e (entry s 2+8) = Kit.key e (entry s 3+120))
    (tok : TokenOK e (entry s 7) (entry s 5)) : SourceAccounts s c := by
  have reg (i : Nat) (hi : i < 8) : InRegion (entry s i) := (hm.laid.2 _ (Nat.le_of_lt (full i hi).1)).1
  have bytes := key_eq_iff.mp eqKeys
  rw [input_key_bytes ag (reg 2 (by decide)) 8 (by decide)] at bytes
  have right : Kit.bytesAt e.mem (entry s 3+120) 32 = Kit.bytesAt s.mem (entry s 3+120) 32 := by
    apply bytesAt_eq_iff.mpr
    intro j hj
    rw [UInt64.add_assoc]
    apply input_flag ag (reg 3 (by decide))
    rw [UInt64.toNat_add,UInt64.toNat_ofNat']; change (120 + j % 2^64) % 2^64 ≤ 200; omega
  rw [right] at bytes
  obtain ⟨program,mint⟩ := tok
  refine ⟨?_,?_,?_⟩
  · unfold tokenOwner chainAccount
    have sz := UInt64.le_iff_toNat_le.mp size
    rw [ld_key ld (full 3 (by decide)) 32 (by rw [← ld_len ld (full 3 (by decide))]; change 32+32 ≤ (chainAccount s c 3).len.toNat; change 165 ≤ _ at sz; omega),UInt64.add_assoc]
    exact bytes.symm
  · change _ ∨ _ at program
    have key : Kit.key e (entry s 7+8) = Kit.key s (entry s 7+8) :=
      key_eq_iff.mpr (input_key_bytes ag (reg 7 (by decide)) 8 (by decide))
    rw [key] at program
    exact program.imp tokenProgram_key_iff.mp token2022_key_iff.mp
  · have ml := ld_len ld (full 5 (by decide))
    rw [input_word ag (reg 5 (by decide)) 80 (by decide),←ml] at mint
    apply Mint2022Ok.congr _ mint
    intro j hj
    apply Eq.trans _ ((ld 5 (full 5 (by decide))).2.2 j hj).symm
    apply ag
    rw [ml] at hj
    have bound := entry_len hm.laid (full 5 (by decide))
    have small := UInt64.lt_iff_toNat_lt.mp hj
    obtain ⟨lo,hi⟩ := reg 5 (by decide)
    rw [UInt64.toNat_add,UInt64.toNat_add]
    change 0x400000000 ≤ (((entry s 5).toNat+88)%(2^64)+j.toNat)%(2^64)
    omega

def CheckedTail (pid : Key) (s after : SvmState) (c : Chain) : Prop :=
  ∃ r f e fresh, f.ret = 168 ∧ InputAgrees s e ∧ PositionAccount pid s c fresh ∧
    Saved .stake s e (r 6) (r 7) (r 8) (r 9) ∧ r 10 = 0x200002000 ∧
    e.readU64 0x200001ff8 = flagWord fresh ∧ Finishes ⟨r,1264,[f],e⟩ after

theorem check_stake (hm : Machine s pid) (ld : Loads c s) (full : ∀ i < 8, Full s i)
    (len : dataLen s = 9) (hdr : OldOrFresh .stake c s pid) (vault : VaultAccounts .stake c s)
    (rem : Remainder .stake s after) : SourceAccounts s c ∧ CheckedTail pid s after c := by
  obtain ⟨r,f,e,ret,ag,owner,tok,saved,sp,ok⟩ := identities rem
  have source := load_source hm ld full vault.2 ag owner tok
  obtain ⟨u,g,z,post,fresh,back,inputs,branch,_,ag',saved',sp',flag,tail⟩ := (visit_position r ret ag saved sp ok).tail
  exact ⟨source,u,g,post,fresh,back,ag',position_account hm ld full len hdr.2 inputs branch,saved',sp',flag,tail⟩

theorem stake_from_entry (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 1)
    (ok : (ofBuild lean_farms).run s after) : SourceAccounts s c ∧ CheckedTail pid s after c := by
  obtain ⟨full,op,wire,len,_,_,_,abi,tail⟩ := classify_success s hm.laid ok
  rw [tag] at wire
  cases op with
  | openFarm | claim | exit => contradiction
  | stake =>
    obtain ⟨hdr,vault,rem⟩ := checked_accounts hm ld full len abi tail
    exact check_stake hm ld full len hdr (vault (by decide)) rem

def PreservesPositionTail : Prop :=
  ∀ {pid c c' s after}, Inv pid c → Machine s pid → (ofBuild lean_farms).on s →
    Loads c s → Stores c s after c' → Lamports c s after c' → (∀ i < 8, Full s i) →
    s.mem (dataPtr s) = FarmOp.stake.tag → dataLen s = FarmOp.stake.length →
    OldOrFresh .stake c s pid → VaultAccounts .stake c s → SourceAccounts s c → CheckedTail pid s after c → Inv pid c'

theorem p4_after_position (pres : PreservesPositionTail) : P4 (ofBuild lean_farms) adapter := by
  apply Opening.p4_of_stake
  intro pid c c' s after inv hm img ld st lam full tag len hdr vault rem _
  have v := vault (by decide)
  obtain ⟨fields,tail⟩ := check_stake hm ld full len hdr v rem
  exact pres inv hm img ld st lam full tag len hdr v fields tail

end FarmAudit.Guard.Staking
