import FarmAudit.StakeTokenInvokeFrame
namespace FarmAudit.Guard.Staking.Token
open LeanSVM Spec Spec.Built FarmSafety
abbrev Tx.cpiState (x : Tx) := image x.base (writesInvokeFrame x)
abbrev Tx.invocation (x : Tx) := decodeCpiInvocation x.cpiState.mem 0x200002ea8 0x200002f10 4 0 0

theorem finish_packet (x : Tx) (region : Region x) (r : Nat → UInt64) (fs : List Frame)
    (regs : RegsEnterTransfer x r) (stack : fs.map Frame.ret = [x.route.callPC+1,168]) :
    ∃ u gs n, Run n ⟨r,442,fs,image x.base (writesEnterTransfer x)⟩ ⟨u,495,gs,x.cpiState⟩ ∧
      gs.map Frame.ret = [x.route.callPC+1,168] ∧ gs = fs ∧ RegsInvokeFrame x u := by
  obtain ⟨u0,gs0,p0,stack,rfl,regs⟩ := traceTransferMetas x region _ _ regs stack
  obtain ⟨u1,gs1,p1,stack,rfl,regs⟩ := traceSourceInfo x region _ _ regs stack
  obtain ⟨u2,gs2,p2,stack,rfl,regs⟩ := traceMintInfo x region _ _ regs stack
  obtain ⟨u3,gs3,p3,stack,rfl,regs⟩ := traceDestInfo x region _ _ regs stack
  obtain ⟨u4,gs4,p4,stack,rfl,regs⟩ := traceAuthorityInfo x region _ _ regs stack
  obtain ⟨u5,gs5,p5,stack,rfl,regs⟩ := traceInvokeFrame x region _ _ regs stack
  exact ⟨_,_,_,(run_append (run_append (run_append (run_append (run_append p0 p1) p2) p3) p4) p5),stack,rfl,regs⟩
end FarmAudit.Guard.Staking.Token
