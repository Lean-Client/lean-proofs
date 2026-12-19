import FarmAudit.LiveInvocation
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

private theorem rd_at (t : SvmState) (a : UInt64) : Kit.rd t.mem a = t.readU64 a := rfl

theorem exit_accepts (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) (inv : LeanFarms.Inv pid c)
    (live : TransferCheckedLive s.cpiHandler (Signed s) pid) :
    ∃ fuel e r fs, let x : ExitPacket := ⟨s,e⟩
      StakeWritten s ⟨r,552,fs,e⟩ ∧ SavedPacket x ∧ x.cpiState.cpiHandler = s.cpiHandler ∧ x.response.1 = 0 ∧
      run lean_farms fuel (start lean_farms s) = some (.exit 0 x.afterCpi) := by
  obtain ⟨n,e,r,fs,path,stack,saved,regs,done⟩ := start_packet machine loads call inv
  let x : ExitPacket := ⟨s,e⟩
  obtain ⟨u,gs,prep,returns,args⟩ := packet_to_invoke x saved r fs regs stack
  have total := run_append path prep
  have hh : x.cpiState.cpiHandler = s.cpiHandler := @run_keeps_handler _ (start lean_farms s) ⟨u,495,gs,x.cpiState⟩ total
  have hl : TransferCheckedLive x.cpiState.cpiHandler (Signed s) pid := Eq.mpr (congrArg (fun h => TransferCheckedLive h (Signed s) pid) hh) live
  have base := stake_suffix machine call done
  have suf := invocation_suffix x saved base
  have keys := packet_key machine call done
  have auth := packet_authority machine loads call inv done
  obtain ⟨_,op,amt,dec⟩ := decoded_payload x
  have ok : x.response.1 = 0 := live_invocation x x.cpiState x.invocation machine loads call inv base suf keys
    (decoded_instruction x) (decoded_metas x) op ((rd_at x.cpiState _).trans amt) dec auth hl
  have result := (run_prefix total 7).trans (invoke_to_exit x u gs args returns)
  rw [ok] at result
  exact ⟨_,e,r,fs,done,saved,hh,ok,result⟩
end FarmAudit
