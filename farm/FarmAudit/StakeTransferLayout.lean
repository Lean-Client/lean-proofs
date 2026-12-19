import FarmAudit.StakeRecordWords
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser

abbrev headerWords (last lo hi total : UInt64) : List RecordWrite :=
  [(.acct 1 88,0x313030534f50464c),(.acct 0 224,total),(.acct 0 216,hi),(.acct 0 208,lo),(.acct 0 200,last)]

def scratchKey (k : Route) (user : Bool) : Option UInt64 :=
  match k with
  | .stale => none
  | .empty => some (if user then 0x200001f08 else 0x200001f18)
  | .simple => some 0x200001f10
  | .carry => some (if user then 0x200001f28 else 0x200001f38)

def keyWrites (k : Route) (s : SvmState) (user : Bool) : List RecordWrite :=
  let i := if user then 2 else 0
  let off : UInt64 := if user then 128 else 96
  let key := fun n : UInt64 => s.readU64 (entry s i+n)
  [(.acct 1 (off+24),key 32),(.acct 1 (off+16),key 24),(.acct 1 (off+8),key 16),(.acct 1 off,key 8)] ++
    match scratchKey k user with | none => [] | some a => [(.frame a,key 32)]

def Route.vector (k : Route) : UInt64 := match k with | .empty | .stale => 0x200001fb0 | _ => 0x200001f90
def Route.callPC (k : Route) : Nat := match k with | .stale => 1672 | .empty => 1596 | .simple => 1426 | .carry => 1516

def transferWrites (k : Route) (s : SvmState) (last lo hi total amt due : UInt64) : List RecordWrite :=
  [(.frame (k.vector+24),entry s 2),(.frame (k.vector+16),entry s 4),(.frame (k.vector+8),entry s 5),(.frame k.vector,entry s 3),
   (.acct 1 184,due),(.acct 1 176,hi),(.acct 1 168,lo),(.acct 1 160,amt)] ++
   keyWrites k s true ++ keyWrites k s false ++ headerWords last lo hi total

structure CallerData (s e : SvmState) : Prop where
  source : e.readU64 0x200001f68 = entry s 3
  mint : e.readU64 0x200001f80 = entry s 5
  vault : e.readU64 0x200001f88 = entry s 4
  token : e.readU64 0x200001f78 = entry s 7
  decimals : e.readU64 0x200001f58 = stakeDecimals s

theorem settled_caller (k : Route) (start : WindowStart pid c s e fresh) (slow : Bool) (z v due : UInt64) :
    let t := settled k s e fresh slow z v due
    InputAgrees s t ∧ CallerData s t := by
  constructor
  · apply stack_inputs (booked_inputs k start.inputs)
    cases k <;> cases fresh <;> cases slow <;> rfl
  · obtain ⟨src,vault,mint,token⟩ := start.spills
    constructor
    · refine (image_word _ _ _ (v := (k.memory s e fresh z).readU64 0x200001f68) ?_).trans ?_
      · cases k <;> cases fresh <;> cases slow <;> rfl
      · rw [memory_image]
        refine (image_word _ _ _ ?_).trans src
        cases k <;> by_cases h : remWord s = 0 <;> simp only [Route.writes,h,ite_true,ite_false] <;> rfl
    · refine (image_word _ _ _ (v := (k.memory s e fresh z).readU64 0x200001f80) ?_).trans ?_
      · cases k <;> cases fresh <;> cases slow <;> rfl
      · rw [memory_image]
        refine (image_word _ _ _ ?_).trans mint
        cases k <;> by_cases h : remWord s = 0 <;> simp only [Route.writes,h,ite_true,ite_false] <;> rfl
    · refine (image_word _ _ _ (v := (k.memory s e fresh z).readU64 0x200001f88) ?_).trans ?_
      · cases k <;> cases fresh <;> cases slow <;> rfl
      · rw [memory_image]
        refine (image_word _ _ _ ?_).trans vault
        cases k <;> by_cases h : remWord s = 0 <;> simp only [Route.writes,h,ite_true,ite_false] <;> rfl
    · refine (image_word _ _ _ (v := (k.memory s e fresh z).readU64 0x200001f78) ?_).trans ?_
      · cases k <;> cases fresh <;> cases slow <;> rfl
      · rw [memory_image]
        refine (image_word _ _ _ ?_).trans token
        cases k <;> by_cases h : remWord s = 0 <;> simp only [Route.writes,h,ite_true,ite_false] <;> rfl
    · refine (image_word _ _ _ (v := (k.memory s e fresh z).readU64 0x200001f58) ?_).trans ?_
      · cases k <;> cases fresh <;> cases slow <;> rfl
      · rw [memory_image]
        apply image_word
        cases k <;> by_cases h : remWord s = 0 <;> simp only [Route.writes,h,ite_true,ite_false] <;> rfl

def Ready (k : Route) (s e after : SvmState) (f : Frame) (last lo hi total amt due : UInt64) : Prop :=
  ∃ u, u 1 = entry s 7 ∧ u 2 = k.vector ∧ u 3 = deposit s ∧ u 4 = stakeDecimals s ∧ u 5 = 0 ∧
    u 8 = entry s 2 ∧ u 9 = deposit s ∧ u 10 = 0x200002000 ∧
    Finishes ⟨u,k.callPC,[f],recordImage s e (transferWrites k s last lo hi total amt due)⟩ after

end FarmAudit.Guard.Staking
