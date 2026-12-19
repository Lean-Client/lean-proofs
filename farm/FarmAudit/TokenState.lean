import FarmAudit.TokenEntry
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

theorem token_words (machine : Machine s pid) (call : ExitCall LeanFarms.adapter pid c s p d)
    (agree : InputAgrees s e) : Kit.key e (entry s 7 + 8) = Kit.tokenProgramKey ∨
    Kit.key e (entry s 7 + 8) = FarmSafety.token2022Key := by
  have full : Full s 7 := call.full 7 (by decide)
  have eq : Kit.bytesAt e.mem (entry s 7 + 8) 32 =
      (c (stakeVault LeanFarms.adapter c (farmOf LeanFarms.adapter c p))).owner :=
    (input_key_bytes (base := entry s 7) agree (machine.laid.2 7 (Nat.le_of_lt full.1)).1 8 (by decide)).trans call.token
  rcases call.mintLive.2.2 with spl | ext
  · exact Or.inl (LeanFarms.tokenProgram_key_iff.mpr (eq.trans spl.1))
  · exact Or.inr (LeanFarms.token2022_key_iff.mpr (eq.trans ext.1))

theorem mint_extensions (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) (agree : InputAgrees s e) :
    Mint2022Ok (fun j => e.mem (entry s 5 + 88 + j)) (e.readU64 (entry s 5 + 80)) := by
  have full : Full s 5 := call.full 5 (by decide)
  have rg : InRegion (entry s 5) := (machine.laid.2 5 (Nat.le_of_lt full.1)).1
  have bounded := LeanFarms.entry_len machine.laid full
  have copy := input_word (p := entry s 5) agree rg 80 (by decide)
  have len := LeanFarms.ld_len loads full
  have mid : keyAt s (entry s 5) = tokenMint (c (stakeVault LeanFarms.adapter c (farmOf LeanFarms.adapter c p))) := call.mint
  rw [←len,mid] at copy
  rw [copy]
  rcases call.mintLive.2.2 with spl | ext
  · apply LeanFarms.Mint2022Ok.short; rw [spl.2]; decide
  · apply LeanFarms.Mint2022Ok.congr _ ext.2.2
    intro j hj
    rw [←mid] at hj ⊢
    have orig := (loads 5 full).2.2 j hj
    change (c (keyAt s (entry s 5))).data j = s.mem (entry s 5 + 88 + j) at orig
    rw [len] at hj
    have hj' := UInt64.lt_iff_toNat_lt.mp hj
    refine orig.trans (agree _ ?_).symm
    obtain ⟨lo,hi⟩ := rg
    rw [UInt64.toNat_add,UInt64.toNat_add]
    change 0x400000000 ≤ (((entry s 5).toNat + 88) % (2^64) + j.toNat) % (2^64)
    omega

structure Restored (f : Frame) (v : Nat → UInt64) : Prop where
  six : v 6 = f.r6
  seven : v 7 = f.r7
  eight : v 8 = f.r8
  nine : v 9 = f.r9
  sp : v 10 = f.r10

theorem pop_result (pc : Nat) (ins : lean_farms.insns.getD pc .bad = .exit)
    (r : Nat → UInt64) (f : Frame) (fs : List Frame) (e : SvmState) :
    ∃ v, step lean_farms.insns ⟨r,pc,f::fs,e⟩ = .running ⟨v,f.ret,fs,e⟩ ∧
      v 0 = r 0 ∧ Restored f v := by
  let v := set (set (set (set (set r 6 f.r6) 7 f.r7) 8 f.r8) 9 f.r9) 10 f.r10
  exact ⟨v,by simp only [step,ins]; rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩⟩

theorem lddw_reg (pc dst : Nat) (k : UInt64) (r : Nat → UInt64) (fs : List Frame) (e : SvmState)
    (ins : lean_farms.insns.getD pc .bad = .lddw dst k) :
    step lean_farms.insns ⟨r,pc,fs,e⟩ = .running ⟨set r dst k,pc+2,fs,e⟩ := by simp only [step,ins]

end FarmAudit
