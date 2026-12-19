import FarmAudit.ExitEntry

namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

/-- Precisely the saved addresses read by the acceptance path after the account walk. -/
structure WalkSlots (s e : SvmState) (r : Nat → UInt64) : Prop where
  cursor : r 9 = entry s (count s)
  sp : r 10 = 0x200001000
  lenWord : e.readU64 (r 9 + 0) = dataLen s
  input : e.readU64 (r 10 + 0xffffffffffffffc0) + 8 = entry s 0
  a1 : e.readU64 (r 10 + 0xffffffffffffff98) = entry s 1
  a2 : e.readU64 (r 10 + 0xffffffffffffffa0) = entry s 2
  a3 : e.readU64 (r 10 + 0xffffffffffffffb0) = entry s 3
  a4 : r 8 = entry s 4
  a5 : r 6 = entry s 5
  a6 : e.readU64 (r 10 + 0xffffffffffffffa8) = entry s 6
  a7 : e.readU64 (r 10 + 0xffffffffffffff90) = entry s 7

/-- Starting with the account walk's saved pointers, the eight marker checks and
    Exit dispatch reach the compiled handler. No hypotheses about marker values. -/
theorem exit_from_walk {pid p d : Key} {c : Chain} {s : SvmState}
    (call : ExitCall LeanFarms.adapter pid c s p d)
    (r : Nat → UInt64) (frames : List Frame) (env : SvmState)
    (w : WalkSlots s env r)
    (markers : ∀ i < 8, env.mem (entry s i) = s.mem (entry s i))
    (region : 0x400000000 ≤ (dataPtr s).toNat)
    (tagFrame : env.mem (dataPtr s) = s.mem (dataPtr s))
    (room : frames.length + 1 < 64) :
    ∃ m, Run 51 ⟨r,42,frames,env⟩ m ∧ m.pc = 502 ∧ m.frames.head?.map Frame.ret = some 126 := by
  have mark (i : Nat) (hi : i < 8) : env.mem (entry s i) = 255 :=
    (markers i hi).trans (call.full i hi).2
  let rr := set r 7 (env.readU64 (r 9 + 0))
  have path0 : Run 1 ⟨r,42,frames,env⟩ ⟨rr,43,frames,env⟩ :=
    (Run.zero _).snoc (by simp only [step, lean_farms_42]; rfl)
  let q0 := set rr 1 (env.readU64 (r 10 + 0xffffffffffffffc0))
  have path2 : Run 2 _ ⟨q0,44,frames,env⟩ := path0.snoc (by simp only [step,lean_farms_43]; rfl)
  have addr0 : (q0 1 + 8) = entry s 0 := by
    exact w.input
  let b0 := set q0 1 (env.mem (q0 1 + 8)).toUInt64
  have path3 : Run 3 _ ⟨b0,45,frames,env⟩ := path2.snoc (by simp only [step,lean_farms_44]; rfl)
  have byte0 : b0 1 = 255 := by
    change (env.mem (q0 1 + 8)).toUInt64 = 255
    rw [addr0, mark 0 (by decide)]; rfl
  have path4 : Run 4 _ ⟨b0,49,frames,env⟩ := path3.snoc (by simp only [step,lean_farms_45,Src.get,byte0]; rfl)
  let q1 := set b0 1 (env.readU64 (r 10 + 0xffffffffffffff98))
  have path5 : Run 5 _ ⟨q1,50,frames,env⟩ := path4.snoc (by simp only [step,lean_farms_49]; rfl)
  have addr1 : (q1 1 + 0) = entry s 1 := by
    rw [UInt64.add_zero]; exact w.a1
  let b1 := set q1 1 (env.mem (q1 1 + 0)).toUInt64
  have path6 : Run 6 _ ⟨b1,51,frames,env⟩ := path5.snoc (by simp only [step,lean_farms_50]; rfl)
  have byte1 : b1 1 = 255 := by
    change (env.mem (q1 1 + 0)).toUInt64 = 255
    rw [addr1, mark 1 (by decide)]; rfl
  have path7 : Run 7 _ ⟨b1,55,frames,env⟩ := path6.snoc (by simp only [step,lean_farms_51,Src.get,byte1]; rfl)
  let q2 := set b1 1 (env.readU64 (r 10 + 0xffffffffffffffa0))
  have path8 : Run 8 _ ⟨q2,56,frames,env⟩ := path7.snoc (by simp only [step,lean_farms_55]; rfl)
  have addr2 : (q2 1 + 0) = entry s 2 := by
    rw [UInt64.add_zero]; exact w.a2
  let b2 := set q2 1 (env.mem (q2 1 + 0)).toUInt64
  have path9 : Run 9 _ ⟨b2,57,frames,env⟩ := path8.snoc (by simp only [step,lean_farms_56]; rfl)
  have byte2 : b2 1 = 255 := by
    change (env.mem (q2 1 + 0)).toUInt64 = 255
    rw [addr2, mark 2 (by decide)]; rfl
  have path10 : Run 10 _ ⟨b2,61,frames,env⟩ := path9.snoc (by simp only [step,lean_farms_57,Src.get,byte2]; rfl)
  let q3 := set b2 1 (env.readU64 (r 10 + 0xffffffffffffffb0))
  have path11 : Run 11 _ ⟨q3,62,frames,env⟩ := path10.snoc (by simp only [step,lean_farms_61]; rfl)
  have addr3 : (q3 1 + 0) = entry s 3 := by
    rw [UInt64.add_zero]; exact w.a3
  let b3 := set q3 1 (env.mem (q3 1 + 0)).toUInt64
  have path12 : Run 12 _ ⟨b3,63,frames,env⟩ := path11.snoc (by simp only [step,lean_farms_62]; rfl)
  have byte3 : b3 1 = 255 := by
    change (env.mem (q3 1 + 0)).toUInt64 = 255
    rw [addr3, mark 3 (by decide)]; rfl
  have path13 : Run 13 _ ⟨b3,67,frames,env⟩ := path12.snoc (by simp only [step,lean_farms_63,Src.get,byte3]; rfl)
  have addr4 : (b3 8 + 0) = entry s 4 := by
    rw [UInt64.add_zero]; exact w.a4
  let b4 := set b3 1 (env.mem (b3 8 + 0)).toUInt64
  have path14 : Run 14 _ ⟨b4,68,frames,env⟩ := path13.snoc (by simp only [step,lean_farms_67]; rfl)
  have byte4 : b4 1 = 255 := by
    change (env.mem (b3 8 + 0)).toUInt64 = 255
    rw [addr4, mark 4 (by decide)]; rfl
  have path15 : Run 15 _ ⟨b4,72,frames,env⟩ := path14.snoc (by simp only [step,lean_farms_68,Src.get,byte4]; rfl)
  have addr5 : (b4 6 + 0) = entry s 5 := by
    rw [UInt64.add_zero]; exact w.a5
  let b5 := set b4 1 (env.mem (b4 6 + 0)).toUInt64
  have path16 : Run 16 _ ⟨b5,73,frames,env⟩ := path15.snoc (by simp only [step,lean_farms_72]; rfl)
  have byte5 : b5 1 = 255 := by
    change (env.mem (b4 6 + 0)).toUInt64 = 255
    rw [addr5, mark 5 (by decide)]; rfl
  have path17 : Run 17 _ ⟨b5,77,frames,env⟩ := path16.snoc (by simp only [step,lean_farms_73,Src.get,byte5]; rfl)
  let q6 := set b5 1 (env.readU64 (r 10 + 0xffffffffffffffa8))
  have path18 : Run 18 _ ⟨q6,78,frames,env⟩ := path17.snoc (by simp only [step,lean_farms_77]; rfl)
  have addr6 : (q6 1 + 0) = entry s 6 := by
    rw [UInt64.add_zero]; exact w.a6
  let b6 := set q6 1 (env.mem (q6 1 + 0)).toUInt64
  have path19 : Run 19 _ ⟨b6,79,frames,env⟩ := path18.snoc (by simp only [step,lean_farms_78]; rfl)
  have byte6 : b6 1 = 255 := by
    change (env.mem (q6 1 + 0)).toUInt64 = 255
    rw [addr6, mark 6 (by decide)]; rfl
  have path20 : Run 20 _ ⟨b6,83,frames,env⟩ := path19.snoc (by simp only [step,lean_farms_79,Src.get,byte6]; rfl)
  let q7 := set b6 1 (env.readU64 (r 10 + 0xffffffffffffff90))
  have path21 : Run 21 _ ⟨q7,84,frames,env⟩ := path20.snoc (by simp only [step,lean_farms_83]; rfl)
  have addr7 : (q7 1 + 0) = entry s 7 := by
    rw [UInt64.add_zero]; exact w.a7
  let b7 := set q7 1 (env.mem (q7 1 + 0)).toUInt64
  have path22 : Run 22 _ ⟨b7,85,frames,env⟩ := path21.snoc (by simp only [step,lean_farms_84]; rfl)
  have byte7 : b7 1 = 255 := by
    change (env.mem (q7 1 + 0)).toUInt64 = 255
    rw [addr7, mark 7 (by decide)]; rfl
  have path23 : Run 23 _ ⟨b7,89,frames,env⟩ := path22.snoc (by simp only [step,lean_farms_85,Src.get,byte7]; rfl)
  obtain ⟨m, tailRun, pc, frame⟩ := call_to_handler call b7 frames env w.cursor w.lenWord w.sp region tagFrame room
  exact ⟨m, run_append path23 tailRun, pc, frame⟩

end FarmAudit
