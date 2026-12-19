import FarmAudit.ExitCheckedWrites
namespace FarmAudit.Guard.Exit
open LeanSVM Spec Spec.Built FarmSafety Parser

theorem packet_regs (machine : Machine s pid) (full : ∀ i < 8, Full s i)
    (done : StakeWritten s ⟨r,552,fs,e⟩) : SavedPacket ⟨s,e⟩ ∧ PacketRegs ⟨s,e⟩ r := by
  obtain ⟨t,agree,loc,bump,dec,effect⟩ := done.saved
  have rg (i : Nat) (h : i < 8) : InRegion (entry s i) :=
    (machine.laid.2 i (Nat.le_of_lt (full i h).1)).1
  have farEntry (a : UInt64) (small : a.toNat + 8 ≤ 0x400000000) (i : Nat) (hi : i < 8)
      (off : UInt64) (bound : off.toNat ≤ 248) : Far a 8 (entry s i + off) 8 := by
    obtain ⟨lo,up⟩ := rg i hi
    unfold Far
    rw [UInt64.toNat_add]
    exact ⟨Or.inl (by omega),by omega,by omega⟩
  have saved (a : UInt64) (ha : a.toNat + 8 ≤ 0x400000000) : e.readU64 a = t.readU64 a := by
    change e = _ at effect
    rw [effect,r64_w64_far (farEntry a ha 1 (by decide) 160 (by decide)),r64_w64_far (farEntry a ha 0 (by decide) 224 (by decide))]
  refine ⟨⟨rg,(saved _ (by decide)).trans loc.vaultSlot,(saved _ (by decide)).trans loc.destSlot,
    (saved _ (by decide)).trans loc.authSlot,(saved _ (by decide)).trans loc.tokenSlot⟩,
    ⟨bump.trans (congrArg UInt8.toUInt64 (input_flag agree (rg 0 (by decide)) 96 (by decide))),done.amount,
    dec.trans (congrArg UInt8.toUInt64 (input_flag agree (rg 5 (by decide)) 132 (by decide))),loc.farmPtr,loc.mintPtr,loc.stackPtr⟩⟩

theorem writes_suffix (machine : Machine s pid) (full : ∀ i < 8, Full s i)
    (done : StakeWritten s m) : SuffixAgrees s m.env := by
  obtain ⟨e,agree,_,_,_,effect⟩ := done.saved
  have region (i : Nat) (h : i < 8) : InRegion (entry s i) := (machine.laid.2 i (Nat.le_of_lt (full i h).1)).1
  intro a ha
  have apart (i : Nat) (h : i < 2) (off : UInt64) (small : off.toNat ≤ 224) : Far a 1 (entry s i + off) 8 := by
    have gap := LeanFarms.entry_apart machine.laid (i := i) (j := 2) h (Nat.le_of_lt (full 2 (by decide)).1) (full i (by omega))
    obtain ⟨_,up⟩ := region i (by omega)
    have lim := a.toNat_lt
    unfold Far
    rw [UInt64.toNat_add]
    exact ⟨Or.inr (by omega),by omega,by omega⟩
  change m.env.readU8 a = _
  rw [effect,r8_w64_far (apart 1 (by decide) 160 (by decide)),r8_w64_far (apart 0 (by decide) 224 (by decide))]
  exact agree _ (Nat.le_trans (region 2 (by decide)).1 ha)

structure Visit (x : ExitPacket) (after : SvmState) : Prop where
  handler : x.cpiState.cpiHandler = x.initial.cpiHandler
  response : (x.cpiState.cpiHandler x.cpiState.mem x.invocation).1 = 0
  invoke : sysInvokeSignedC 0x200002ea8 0x200002f10 4 0x200001ff0 1 x.cpiState = .ok 0 after

def Booking (s after : SvmState) : Prop :=
  s.readU64 (stakeAddr s) ≤ s.readU64 (totalAddr s) ∧
  ∃ e r fs, let x : ExitPacket := ⟨s,e⟩
    StakeWritten s ⟨r,552,fs,e⟩ ∧ SavedPacket x ∧ Visit x after

theorem booked_exit (machine : Machine s pid) (full : ∀ i < 8, Full s i)
    (tail : IdentityTail .exit s after) : Booking s after := by
  obtain ⟨r,f,e,id,rest⟩ := tail
  obtain ⟨le,w,t,_,done,handler,next⟩ := writes machine full id rest
  let x : ExitPacket := ⟨s,t⟩
  obtain ⟨saved,regs⟩ := packet_regs machine full done
  obtain ⟨u,gs,prep,returns,args⟩ := packet_to_invoke x saved w [f] regs done.caller
  have hh : x.cpiState.cpiHandler = s.cpiHandler :=
    (@run_keeps_handler _ ⟨w,552,[f],t⟩ ⟨u,495,gs,x.cpiState⟩ prep).trans handler
  obtain ⟨fuel,observed⟩ := finish_tail prep next
  have unique := terminal_unique lean_farms.insns ⟨u,495,gs,x.cpiState⟩ (invoke_to_exit x u gs args returns) observed
  obtain ⟨ok,aft⟩ := Out.exit.inj unique
  have invoke := invoke_outcome x
  rw [ok,aft] at invoke
  exact ⟨le,t,w,[f],done,saved,hh,ok,invoke⟩

end FarmAudit.Guard.Exit
