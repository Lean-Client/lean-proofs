import Lean
import FarmAudit.FarmElfP4

-- Check the declared type, including the program and adapter. No new premises.
#guard_expr (type_of% @FarmAudit.elf_p4) =
  FarmSafety.P4 (FarmSafety.ofBuild Spec.Built.lean_farms) LeanFarms.adapter

open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for ax in ← collectAxioms `FarmAudit.elf_p4 do
    unless allowed.contains ax do throwError "unexpected axiom {ax}"

#print axioms FarmAudit.elf_p4
