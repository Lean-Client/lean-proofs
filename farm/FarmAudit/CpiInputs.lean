import FarmAudit.StackImage
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

/-- The machine at entry, and its memory immediately after the two stake writes. -/
structure ExitPacket where
  initial : SvmState
  base : SvmState

abbrev ExitPacket.account (x : ExitPacket) (i : Nat) := entry x.initial i
abbrev ExitPacket.amount (x : ExitPacket) := x.initial.readU64 (stakeAddr x.initial)
abbrev ExitPacket.bump (x : ExitPacket) := x.initial.readU8 (x.account 0 + 96)
abbrev ExitPacket.decimals (x : ExitPacket) := x.initial.readU8 (x.account 5 + 132)

structure SavedPacket (x : ExitPacket) : Prop where
  region : ∀ i < 8, InRegion (x.account i)
  vault : x.base.readU64 0x200001f70 = x.account 4
  dest : x.base.readU64 0x200001f88 = x.account 3
  auth : x.base.readU64 0x200001f80 = x.account 6
  token : x.base.readU64 0x200001f78 = x.account 7

theorem input_flag (h : InputAgrees s e) (rg : InRegion p) (off : UInt64) (n : off.toNat ≤ 200) :
    e.readU8 (p+off) = s.readU8 (p+off) := by
  apply h
  obtain ⟨lo,hi⟩ := rg
  rw [UInt64.toNat_add]; omega

structure PacketRegs (x : ExitPacket) (r : Nat → UInt64) : Prop where
  bump : r 1 = x.bump.toUInt64
  amount : r 3 = x.amount
  decimals : r 4 = x.decimals.toUInt64
  farm : r 6 = x.account 0
  mint : r 9 = x.account 5
  sp : r 10 = 0x200002000

theorem start_packet (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) (inv : LeanFarms.Inv pid c) :
    ∃ n e r fs, Run n (start lean_farms s) ⟨r,552,fs,e⟩ ∧ fs.map Frame.ret = [126] ∧
      SavedPacket ⟨s,e⟩ ∧ PacketRegs ⟨s,e⟩ r ∧ StakeWritten s ⟨r,552,fs,e⟩ := by
  obtain ⟨n,⟨r,k,fs,e⟩,path,pc,done⟩ := start_after_stake_writes machine loads call inv
  change k = 552 at pc
  subst k
  obtain ⟨t,agree,loc,bump,dec,effect⟩ := done.saved
  have rg (i : Nat) (h : i < 8) : InRegion (entry s i) :=
    (machine.laid.2 i (Nat.le_of_lt (call.full i h).1)).1
  have farEntry (a : UInt64) (small : a.toNat + 8 ≤ 0x400000000) (i : Nat) (hi : i < 8)
      (off : UInt64) (bound : off.toNat ≤ 248) : Far a 8 (entry s i + off) 8 := by
    obtain ⟨lo,up⟩ := rg i hi
    unfold Far
    rw [UInt64.toNat_add]
    exact ⟨Or.inl (by omega),by omega,by omega⟩
  have saved (a : UInt64) (ha : a.toNat + 8 ≤ 0x400000000) : e.readU64 a = t.readU64 a := by
    change e = _ at effect
    rw [effect,r64_w64_far (farEntry a ha 1 (by decide) 160 (by decide)),r64_w64_far (farEntry a ha 0 (by decide) 224 (by decide))]
  refine ⟨n,e,r,fs,path,done.caller,⟨rg,(saved _ (by decide)).trans loc.vaultSlot,(saved _ (by decide)).trans loc.destSlot,
    (saved _ (by decide)).trans loc.authSlot,(saved _ (by decide)).trans loc.tokenSlot⟩,
    ⟨bump.trans (congrArg UInt8.toUInt64 (input_flag agree (rg 0 (by decide)) 96 (by decide))),done.amount,
    dec.trans (congrArg UInt8.toUInt64 (input_flag agree (rg 5 (by decide)) 132 (by decide))),loc.farmPtr,loc.mintPtr,loc.stackPtr⟩,done⟩

theorem step_store (r : Nat → UInt64) (fs : List Frame) (e : SvmState) (pc k dst : Nat)
    (src : Src) (off addr val : UInt64) (ins : lean_farms.insns.getD pc .bad = .store k dst src off)
    (av : r dst + off = addr) (vv : src.get r = val) :
    step lean_farms.insns ⟨r,pc,fs,e⟩ = .running ⟨r,pc+1,fs,store e addr k val⟩ := by
  simp only [step,ins,av,vv]

theorem step_load (r : Nat → UInt64) (fs : List Frame) (e : SvmState) (pc k dst src : Nat)
    (off addr val : UInt64) (ins : lean_farms.insns.getD pc .bad = .load k dst src off)
    (av : r src + off = addr) (vv : load e addr k = val) :
    step lean_farms.insns ⟨r,pc,fs,e⟩ = .running ⟨set r dst val,pc+1,fs,e⟩ := by
  simp only [step,ins,av,vv]

theorem step_mov (r : Nat → UInt64) (fs : List Frame) (e : SvmState) (pc dst : Nat)
    (src : Src) (v : UInt64) (ins : lean_farms.insns.getD pc .bad = .alu true 0xb0 dst src)
    (vv : src.get r = v) :
    step lean_farms.insns ⟨r,pc,fs,e⟩ = .running ⟨set r dst v,pc+1,fs,e⟩ := by
  simp only [step,ins]; change Out.running ⟨set r dst (src.get r),_,_,_⟩ = _; rw [vv]
theorem address_add (v off out : UInt64) {a : UInt64} (h : a = v) (norm : v + off = out) : a + off = out :=
  (congrArg (· + off) h).trans norm

end FarmAudit
