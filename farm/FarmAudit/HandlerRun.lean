import FarmAudit.AccountSetup

namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

/-- Removing a verified running prefix consumes exactly its length in interpreter fuel. -/
theorem run_prefix {n : Nat} {a b : Mach} (path : Run n a b) (fuel : Nat) :
    run lean_farms (n + fuel) a = run lean_farms fuel b := by
  induction path generalizing fuel with
  | zero => simp only [Nat.zero_add]
  | @snoc j _ u v _ ins ih =>
    rw [show j + 1 + fuel = j + (fuel+1) by omega,ih]
    simp only [run,runI,ins]


/-- Standard Machine supplies the input layout. Any verified continuation at PC 502
    transfers to the entry with the same result and an explicit prefix fuel offset. -/
theorem exit_run_at_handler {s : SvmState} {pid p d : Key} {c : Chain}
    (machine : Machine s pid) (call : ExitCall LeanFarms.adapter pid c s p d) :
    ∃ n m, Run n (start lean_farms s) m ∧ m.pc = 502 ∧
      m.frames.head?.map Frame.ret = some 126 ∧
      ∀ fuel, run lean_farms (n+fuel) (start lean_farms s) = run lean_farms fuel m := by
  obtain ⟨n,m,path,pc,ret⟩ := start_to_exit_handler call machine.laid
  exact ⟨n,m,path,pc,ret,run_prefix path⟩

end FarmAudit
