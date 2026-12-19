import FarmAudit.ExitAuthority
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

/-- One witness for the initialized packet, decoded transfer, derived authority and program exit. -/
theorem exit_checked_transfer (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) (inv : LeanFarms.Inv pid c) :
    ∃ n e r fs, let x : ExitPacket := ⟨s,e⟩
      StakeWritten s ⟨r,552,fs,e⟩ ∧
      Kit.Derived x.cpiState.mem x.invocation pid (keyAt s (entry s 6)) ∧
      run lean_farms (n+192+7) (start lean_farms s) = some (.exit x.response.1 x.afterCpi) := by
  obtain ⟨n,e,r,fs,path,stack,saved,regs,done⟩ := start_packet machine loads call inv
  let x : ExitPacket := ⟨s,e⟩
  obtain ⟨u,gs,prep,returns,args⟩ := packet_to_invoke x saved r fs regs stack
  have derived := packet_authority (m := ⟨r,552,fs,e⟩) machine loads call inv done
  dsimp only at derived
  have authKey := packet_key (m := ⟨r,552,fs,e⟩) machine call done 6 (by decide)
  dsimp only at authKey
  rw [authKey] at derived
  exact ⟨n,e,r,fs,done,derived,
    (run_prefix (run_append path prep) 7).trans (invoke_to_exit x u gs args returns)⟩

theorem failed_cpi_state (x : ExitPacket) (h : x.response.1 ≠ 0) : x.afterCpi = x.cpiState := by
  simp [ExitPacket.afterCpi,h]

theorem successful_cpi_frame (x : ExitPacket) (ok : x.response.1 = 0) (addr : UInt64)
    (outside : cpiAddrWritable x.response.2 x.invocation.infos addr = false) :
    x.afterCpi.mem addr = x.cpiState.mem addr := by
  simp only [ExitPacket.afterCpi,ok,ite_true,outside,Bool.false_eq_true,ite_false]

end FarmAudit
