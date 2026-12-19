import FarmAudit.StakeAccrualBook
namespace FarmAudit.Guard.Staking
open LeanSVM Spec FarmSafety Parser

def Route.lowAddr : Route → UInt64 | .simple => 0x200001f18 | .carry => 0x200001f08 | _ => 0x200001f48
def Route.highAddr : Route → UInt64 | .simple => 0x200001f38 | .carry => 0x200001f18 | _ => 0x200001f40
def Route.amountAddr : Route → UInt64 | .stale => 0x200001f20 | _ => 0x200001f10
def Route.dueAddr : Route → UInt64 | .stale => 0x200001f28 | .empty => 0x200001f38 | .simple => 0x200001f08 | .carry => 0x200001f20
def Route.joinPC : Route → Nat | .stale => 1618 | .empty => 1538 | .simple => 1368 | .carry => 1458
def Route.returnPC : Route → Nat | .stale => 1615 | .empty => 1535 | .simple => 1365 | .carry => 1455

def Route.writes (k : Route) (s e : SvmState) (fresh : Bool) (z : UInt64) : List StackWrite :=
  let initial := .word 0x200001f30 (effectiveSlot s) :: savedWrites s ++ clockWrites e ++ prepWrites s fresh
  let fraction := .word 0x200001ff8 z :: (if remWord s = 0 then [] else [.word 0x200002ff8 z]) ++
    .word 0x200001f28 (emissionWord s) :: initial
  let combinedWords := [.word 0x200001f28 (room s),.word 0x200001f38 (highWord s),.word 0x200001f20 z] ++ fraction
  match k with
  | .stale | .empty => initial
  | .simple => .word 0x200001f18 (oldLo s + z) :: combinedWords
  | .carry => .word 0x200001f08 (z - room s) :: .word 0x200001f18 (highWord s + 1) :: combinedWords

theorem memory_image (k : Route) : k.memory s e fresh z = image e (k.writes s e fresh z) := by
  cases k <;> by_cases rem : remWord s = 0 <;>
    simp only [Route.memory,Route.writes,combined,savedHigh,savedFraction,fractionResult,Fraction.fractionEnv,rem,ite_true,ite_false] <;> rfl

theorem booked_inputs (k : Route) (ag : InputAgrees s e) : InputAgrees s (k.memory s e fresh z) := by
  rw [memory_image]
  apply stack_inputs ag
  cases k <;> by_cases rem : remWord s = 0 <;> simp only [Route.writes,rem,ite_true,ite_false] <;> rfl

theorem booked_words (k : Route) (s e : SvmState) (fresh : Bool) (z : UInt64) :
    (k.memory s e fresh z).readU64 0x200001f70 = flagWord fresh ∧
    (k.memory s e fresh z).readU64 k.lowAddr = k.low s z ∧
    (k.memory s e fresh z).readU64 k.highAddr = k.high s := by
  rw [memory_image]
  refine ⟨image_word _ _ _ ?_,image_word _ _ _ ?_,image_word _ _ _ ?_⟩
  all_goals cases k <;> by_cases rem : remWord s = 0 <;> simp only [Route.writes,rem,ite_true,ite_false] <;> rfl

end FarmAudit.Guard.Staking
