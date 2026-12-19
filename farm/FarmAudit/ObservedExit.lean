import FarmAudit.RewardSafeExit
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

theorem terminal_unique (code : Array Insn) (m : Mach)
    (h : runI code n m = some a) (h' : runI code n' m = some b) : a = b := by
  induction n generalizing m n' with
  | zero => contradiction
  | succ n ih =>
    cases n' with
    | zero => contradiction
    | succ n' =>
      cases eq : step code m with
      | running v => exact ih v (by simpa only [runI,eq] using h) (by simpa only [runI,eq] using h')
      | fault pc => simp only [runI,eq,Option.some.injEq] at h h'; exact h.symm.trans h'
      | exit rc env => simp only [runI,eq,Option.some.injEq] at h h'; exact h.symm.trans h'

/-- A successful exit already observed in a history supplies the token response and final state.
No liveness assumption about other invocations is needed. -/
theorem observed_effect (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) (facts : PrincipalFacts pid c p)
    (observed : (ofBuild lean_farms).run s after) :
    ∃ e r fs, let x : ExitPacket := ⟨s,e⟩
      StakeWritten s ⟨r,552,fs,e⟩ ∧ SavedPacket x ∧
      TransferEffect x.cpiState after (x.account 4+152) (x.account 3+152) x.amount := by
  obtain ⟨n,e,r,fs,path,stack,saved,regs,done⟩ := Principal.start_packet machine loads call facts
  let x : ExitPacket := ⟨s,e⟩
  obtain ⟨u,gs,prep,returns,args⟩ := packet_to_invoke x saved r fs regs stack
  have route := run_append path prep
  have hh : x.cpiState.cpiHandler = s.cpiHandler :=
    @run_keeps_handler _ (start lean_farms s) ⟨u,495,gs,x.cpiState⟩ route
  have traced := (run_prefix route 7).trans (invoke_to_exit x u gs args returns)
  obtain ⟨fuel,run⟩ := observed
  have unique := terminal_unique lean_farms.insns (start lean_farms s) (n := n+192+7) (n' := fuel) traced run
  obtain ⟨ok,aft⟩ := Out.exit.inj unique
  have invoke := invoke_outcome x
  rw [ok,aft] at invoke
  obtain ⟨_,op,amt,_⟩ := decoded_payload x
  have base := stake_suffix machine call done
  exact ⟨e,r,fs,done,saved,packet_effect x x.cpiState after x.invocation machine loads call base
    (invocation_suffix x saved base) hh invoke rfl (decoded_instruction x)
    (packet_key machine call done 7 (by decide)) op amt⟩
end FarmAudit
