import FarmAudit.FarmElfP1
import FarmAudit.FarmElfP2
import FarmAudit.FarmElfP3
import FarmAudit.FarmElfP4
import FarmAudit.FarmElfP5
import FarmAudit.FarmElfP6
import FarmAudit.FarmElfP7

namespace FarmAudit
open LeanSVM Spec.Built FarmSafety LeanFarms

/-- All seven FarmSafety slots at the same decoded program and adapter. -/
theorem elf_standard :
    P1 (ofBuild lean_farms) adapter ∧ P2 (ofBuild lean_farms) adapter ∧
    P3 (ofBuild lean_farms) adapter ∧ P4 (ofBuild lean_farms) adapter ∧
    P5 (ofBuild lean_farms) adapter ∧ P6 (ofBuild lean_farms) adapter ∧ P7 (ofBuild lean_farms) adapter :=
  ⟨elf_p1,elf_p2,elf_p3,elf_p4,elf_p5,elf_p6,elf_p7⟩
end FarmAudit
