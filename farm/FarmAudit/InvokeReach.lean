import FarmAudit.InvokeFrame
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

abbrev ExitPacket.cpiState (x : ExitPacket) := image x.base (writesInvokeFrame x)
abbrev ExitPacket.invocation (x : ExitPacket) :=
  decodeCpiInvocation x.cpiState.mem 0x200002ea8 0x200002f10 4 0x200001ff0 1

theorem packet_to_invoke (x : ExitPacket) (saved : SavedPacket x) (r : Nat → UInt64) (fs : List Frame)
    (regs : PacketRegs x r) (stack : fs.map Frame.ret = [126]) :
    ∃ u gs, Run 192 ⟨r,552,fs,x.base⟩ ⟨u,495,gs,x.cpiState⟩ ∧
      gs.map Frame.ret = [583,126] ∧ RegsInvokeFrame x u := by
  obtain ⟨r0,fs0,p0,stack,regs⟩ := traceExitVector x saved _ _ regs stack
  obtain ⟨r1,fs1,p1,stack,regs⟩ := traceExitSeeds x saved _ _ regs stack
  obtain ⟨r2,fs2,p2,stack,regs⟩ := traceEnterTransfer x saved _ _ regs stack
  obtain ⟨r3,fs3,p3,stack,regs⟩ := traceTransferMetas x saved _ _ regs stack
  obtain ⟨r4,fs4,p4,stack,regs⟩ := traceSourceInfo x saved _ _ regs stack
  obtain ⟨r5,fs5,p5,stack,regs⟩ := traceMintInfo x saved _ _ regs stack
  obtain ⟨r6,fs6,p6,stack,regs⟩ := traceDestInfo x saved _ _ regs stack
  obtain ⟨r7,fs7,p7,stack,regs⟩ := traceAuthorityInfo x saved _ _ regs stack
  obtain ⟨r8,fs8,p8,stack,regs⟩ := traceInvokeFrame x saved _ _ regs stack
  exact ⟨_,_,(run_append (run_append (run_append (run_append (run_append (run_append (run_append (run_append p0 p1) p2) p3) p4) p5) p6) p7) p8),stack,regs⟩

theorem start_to_invoke (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) (inv : LeanFarms.Inv pid c) :
    ∃ n e r fs, let x : ExitPacket := ⟨s,e⟩
      Run n (start lean_farms s) ⟨r,495,fs,x.cpiState⟩ ∧ fs.map Frame.ret = [583,126] ∧
      SavedPacket x ∧ RegsInvokeFrame x r ∧ e.readU64 (stakeAddr s) = 0 ∧
      e.readU64 (totalAddr s) = s.readU64 (totalAddr s) - s.readU64 (stakeAddr s) := by
  obtain ⟨_,e,r,fs,start,stack,saved,regs,done⟩ := start_packet machine loads call inv
  obtain ⟨u,gs,more,ret,args⟩ := packet_to_invoke _ saved r fs regs stack
  exact ⟨_,e,u,gs,run_append start more,ret,saved,args,done.stakeZero,done.total⟩
end FarmAudit
