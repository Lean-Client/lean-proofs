import FarmAudit.ParserCursor
namespace FarmAudit.Parser
open LeanSVM Spec Spec.Built FarmSafety
theorem read_markers {s : SvmState} (r : Nat → UInt64) (env : SvmState)
    (w : WalkSlots s env r) (ok : Finishes ⟨r,42,[],env⟩ after)
    (markers : ∀ i < 8, env.mem (entry s i) = s.mem (entry s i)) :
    (∀ i < 8, s.mem (entry s i) = 255) ∧ ∃ v, Run 23 ⟨r,42,[],env⟩ ⟨v,89,[],env⟩ ∧
      v 7 = dataLen s ∧ v 6 = r 6 ∧ v 8 = r 8 ∧ v 9 = r 9 ∧ v 10 = r 10 := by
  let rr := set r 7 (env.readU64 (r 9 + 0))
  have path0 : Run 1 ⟨r,42,[],env⟩ ⟨rr,43,[],env⟩ :=
    (Run.zero _).snoc (by simp only [step, lean_farms_42]; rfl)
  let q0 := set rr 1 (env.readU64 (r 10 + 0xffffffffffffffc0))
  have path2 : Run 2 _ ⟨q0,44,[],env⟩ := path0.snoc (by simp only [step,lean_farms_43]; rfl)
  have addr0 : (q0 1 + 8) = entry s 0 := by
    exact w.input
  let b0 := set q0 1 (env.mem (q0 1 + 8)).toUInt64
  have path3 : Run 3 _ ⟨b0,45,[],env⟩ := path2.snoc (by simp only [step,lean_farms_44]; rfl)
  have byte0 := compare_passed b0 env 45 1 255 (finish_tail path3 ok)
    lean_farms_45 lean_farms_46 lean_farms_48 (by decide)
  have stored0 : s.mem (entry s 0) = 255 := by
    have h := congrArg UInt64.toUInt8 byte0
    change (env.mem _).toUInt64.toUInt8 = 255 at h
    rw [UInt8.toUInt8_toUInt64,addr0,markers 0 (by decide)] at h
    exact h
  have path4 : Run 4 _ ⟨b0,49,[],env⟩ := path3.snoc (by simp only [step,lean_farms_45,Src.get,byte0]; rfl)
  let q1 := set b0 1 (env.readU64 (r 10 + 0xffffffffffffff98))
  have path5 : Run 5 _ ⟨q1,50,[],env⟩ := path4.snoc (by simp only [step,lean_farms_49]; rfl)
  have addr1 : (q1 1 + 0) = entry s 1 := by
    rw [UInt64.add_zero]; exact w.a1
  let b1 := set q1 1 (env.mem (q1 1 + 0)).toUInt64
  have path6 : Run 6 _ ⟨b1,51,[],env⟩ := path5.snoc (by simp only [step,lean_farms_50]; rfl)
  have byte1 := compare_passed b1 env 51 1 255 (finish_tail path6 ok)
    lean_farms_51 lean_farms_52 lean_farms_54 (by decide)
  have stored1 : s.mem (entry s 1) = 255 := by
    have h := congrArg UInt64.toUInt8 byte1
    change (env.mem _).toUInt64.toUInt8 = 255 at h
    rw [UInt8.toUInt8_toUInt64,addr1,markers 1 (by decide)] at h
    exact h
  have path7 : Run 7 _ ⟨b1,55,[],env⟩ := path6.snoc (by simp only [step,lean_farms_51,Src.get,byte1]; rfl)
  let q2 := set b1 1 (env.readU64 (r 10 + 0xffffffffffffffa0))
  have path8 : Run 8 _ ⟨q2,56,[],env⟩ := path7.snoc (by simp only [step,lean_farms_55]; rfl)
  have addr2 : (q2 1 + 0) = entry s 2 := by
    rw [UInt64.add_zero]; exact w.a2
  let b2 := set q2 1 (env.mem (q2 1 + 0)).toUInt64
  have path9 : Run 9 _ ⟨b2,57,[],env⟩ := path8.snoc (by simp only [step,lean_farms_56]; rfl)
  have byte2 := compare_passed b2 env 57 1 255 (finish_tail path9 ok)
    lean_farms_57 lean_farms_58 lean_farms_60 (by decide)
  have stored2 : s.mem (entry s 2) = 255 := by
    have h := congrArg UInt64.toUInt8 byte2
    change (env.mem _).toUInt64.toUInt8 = 255 at h
    rw [UInt8.toUInt8_toUInt64,addr2,markers 2 (by decide)] at h
    exact h
  have path10 : Run 10 _ ⟨b2,61,[],env⟩ := path9.snoc (by simp only [step,lean_farms_57,Src.get,byte2]; rfl)
  let q3 := set b2 1 (env.readU64 (r 10 + 0xffffffffffffffb0))
  have path11 : Run 11 _ ⟨q3,62,[],env⟩ := path10.snoc (by simp only [step,lean_farms_61]; rfl)
  have addr3 : (q3 1 + 0) = entry s 3 := by
    rw [UInt64.add_zero]; exact w.a3
  let b3 := set q3 1 (env.mem (q3 1 + 0)).toUInt64
  have path12 : Run 12 _ ⟨b3,63,[],env⟩ := path11.snoc (by simp only [step,lean_farms_62]; rfl)
  have byte3 := compare_passed b3 env 63 1 255 (finish_tail path12 ok)
    lean_farms_63 lean_farms_64 lean_farms_66 (by decide)
  have stored3 : s.mem (entry s 3) = 255 := by
    have h := congrArg UInt64.toUInt8 byte3
    change (env.mem _).toUInt64.toUInt8 = 255 at h
    rw [UInt8.toUInt8_toUInt64,addr3,markers 3 (by decide)] at h
    exact h
  have path13 : Run 13 _ ⟨b3,67,[],env⟩ := path12.snoc (by simp only [step,lean_farms_63,Src.get,byte3]; rfl)
  have addr4 : (b3 8 + 0) = entry s 4 := by
    rw [UInt64.add_zero]; exact w.a4
  let b4 := set b3 1 (env.mem (b3 8 + 0)).toUInt64
  have path14 : Run 14 _ ⟨b4,68,[],env⟩ := path13.snoc (by simp only [step,lean_farms_67]; rfl)
  have byte4 := compare_passed b4 env 68 1 255 (finish_tail path14 ok)
    lean_farms_68 lean_farms_69 lean_farms_71 (by decide)
  have stored4 : s.mem (entry s 4) = 255 := by
    have h := congrArg UInt64.toUInt8 byte4
    change (env.mem _).toUInt64.toUInt8 = 255 at h
    rw [UInt8.toUInt8_toUInt64,addr4,markers 4 (by decide)] at h
    exact h
  have path15 : Run 15 _ ⟨b4,72,[],env⟩ := path14.snoc (by simp only [step,lean_farms_68,Src.get,byte4]; rfl)
  have addr5 : (b4 6 + 0) = entry s 5 := by
    rw [UInt64.add_zero]; exact w.a5
  let b5 := set b4 1 (env.mem (b4 6 + 0)).toUInt64
  have path16 : Run 16 _ ⟨b5,73,[],env⟩ := path15.snoc (by simp only [step,lean_farms_72]; rfl)
  have byte5 := compare_passed b5 env 73 1 255 (finish_tail path16 ok)
    lean_farms_73 lean_farms_74 lean_farms_76 (by decide)
  have stored5 : s.mem (entry s 5) = 255 := by
    have h := congrArg UInt64.toUInt8 byte5
    change (env.mem _).toUInt64.toUInt8 = 255 at h
    rw [UInt8.toUInt8_toUInt64,addr5,markers 5 (by decide)] at h
    exact h
  have path17 : Run 17 _ ⟨b5,77,[],env⟩ := path16.snoc (by simp only [step,lean_farms_73,Src.get,byte5]; rfl)
  let q6 := set b5 1 (env.readU64 (r 10 + 0xffffffffffffffa8))
  have path18 : Run 18 _ ⟨q6,78,[],env⟩ := path17.snoc (by simp only [step,lean_farms_77]; rfl)
  have addr6 : (q6 1 + 0) = entry s 6 := by
    rw [UInt64.add_zero]; exact w.a6
  let b6 := set q6 1 (env.mem (q6 1 + 0)).toUInt64
  have path19 : Run 19 _ ⟨b6,79,[],env⟩ := path18.snoc (by simp only [step,lean_farms_78]; rfl)
  have byte6 := compare_passed b6 env 79 1 255 (finish_tail path19 ok)
    lean_farms_79 lean_farms_80 lean_farms_82 (by decide)
  have stored6 : s.mem (entry s 6) = 255 := by
    have h := congrArg UInt64.toUInt8 byte6
    change (env.mem _).toUInt64.toUInt8 = 255 at h
    rw [UInt8.toUInt8_toUInt64,addr6,markers 6 (by decide)] at h
    exact h
  have path20 : Run 20 _ ⟨b6,83,[],env⟩ := path19.snoc (by simp only [step,lean_farms_79,Src.get,byte6]; rfl)
  let q7 := set b6 1 (env.readU64 (r 10 + 0xffffffffffffff90))
  have path21 : Run 21 _ ⟨q7,84,[],env⟩ := path20.snoc (by simp only [step,lean_farms_83]; rfl)
  have addr7 : (q7 1 + 0) = entry s 7 := by
    rw [UInt64.add_zero]; exact w.a7
  let b7 := set q7 1 (env.mem (q7 1 + 0)).toUInt64
  have path22 : Run 22 _ ⟨b7,85,[],env⟩ := path21.snoc (by simp only [step,lean_farms_84]; rfl)
  have byte7 := compare_passed b7 env 85 1 255 (finish_tail path22 ok)
    lean_farms_85 lean_farms_86 lean_farms_88 (by decide)
  have stored7 : s.mem (entry s 7) = 255 := by
    have h := congrArg UInt64.toUInt8 byte7
    change (env.mem _).toUInt64.toUInt8 = 255 at h
    rw [UInt8.toUInt8_toUInt64,addr7,markers 7 (by decide)] at h
    exact h
  have path23 : Run 23 _ ⟨b7,89,[],env⟩ := path22.snoc (by simp only [step,lean_farms_85,Src.get,byte7]; rfl)
  refine ⟨?_,b7,path23,w.lenWord,rfl,rfl,rfl,rfl⟩
  intro j hj
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

end FarmAudit.Parser
