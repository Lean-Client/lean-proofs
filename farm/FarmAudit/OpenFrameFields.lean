import FarmAudit.OpenTokenMints

namespace FarmAudit.Guard.Opening
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

theorem open_frame_0 (hm : Machine s pid) (full : ∀ i < 8, Full s i) (ld : Loads c s)
    (st : Stores c s after c') (frame : LeanFarms.Frame s after 0x400000000 (openWrites s)) :
    SameExcept (chainAccount s c' 0) (chainAccount s c 0) [(0,152)] := by
  apply sameExcept_of_frame hm.laid (by decide : (0x400000000 : UInt64).toNat ≤ 0x400000000) frame ld st (full 0 (by decide))
  intro w mem
  simp only [openWrites,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact hw_here hm.laid (full 0 (by decide)) 88 152 [(0,152)] (by decide) (by decide) (by decide)
  · exact hw_other hm.laid (full 0 (by decide)) (full 2 (by decide)) (by decide) 152 8 (by decide) [(0,152)]
  · exact hw_other hm.laid (full 0 (by decide)) (full 3 (by decide)) (by decide) 152 8 (by decide) [(0,152)]

theorem open_frame_2 (hm : Machine s pid) (full : ∀ i < 8, Full s i) (ld : Loads c s)
    (st : Stores c s after c') (frame : LeanFarms.Frame s after 0x400000000 (openWrites s)) :
    SameExcept (chainAccount s c' 2) (chainAccount s c 2) [(64,8)] := by
  apply sameExcept_of_frame hm.laid (by decide : (0x400000000 : UInt64).toNat ≤ 0x400000000) frame ld st (full 2 (by decide))
  intro w mem
  simp only [openWrites,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact hw_other hm.laid (full 2 (by decide)) (full 0 (by decide)) (by decide) 88 152 (by decide) [(64,8)]
  · exact hw_here hm.laid (full 2 (by decide)) 152 8 [(64,8)] (by decide) (by decide) (by decide)
  · exact hw_other hm.laid (full 2 (by decide)) (full 3 (by decide)) (by decide) 152 8 (by decide) [(64,8)]

theorem open_frame_3 (hm : Machine s pid) (full : ∀ i < 8, Full s i) (ld : Loads c s)
    (st : Stores c s after c') (frame : LeanFarms.Frame s after 0x400000000 (openWrites s)) :
    SameExcept (chainAccount s c' 3) (chainAccount s c 3) [(64,8)] := by
  apply sameExcept_of_frame hm.laid (by decide : (0x400000000 : UInt64).toNat ≤ 0x400000000) frame ld st (full 3 (by decide))
  intro w mem
  simp only [openWrites,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact hw_other hm.laid (full 3 (by decide)) (full 0 (by decide)) (by decide) 88 152 (by decide) [(64,8)]
  · exact hw_other hm.laid (full 3 (by decide)) (full 2 (by decide)) (by decide) 152 8 (by decide) [(64,8)]
  · exact hw_here hm.laid (full 3 (by decide)) 152 8 [(64,8)] (by decide) (by decide) (by decide)

theorem stored_keys {a : Account} (rec : StoredRecord s a) :
    a.u8 8 = s.readU8 (dataPtr s+1) ∧ a.key 16 = keyAt s (entry s 7) ∧ a.key 48 = keyAt s (entry s 3) := by
  obtain ⟨_,b,s0,s1,s2,s3,r0,r1,r2,r3,_⟩ := rec
  refine ⟨mem_of_readU64_byte (s := ({ mem := a.data } : SvmState)) b,?_,?_⟩
  · apply (key_eq_iff (s := ({ mem := a.data } : SvmState)) (t := s) (p := 16) (q := entry s 7+8)).mp
    simp only [Kit.key,Prod.mk.injEq,UInt64.add_assoc,UInt64.reduceAdd]
    exact ⟨s0,s1,s2,s3⟩
  · apply (key_eq_iff (s := ({ mem := a.data } : SvmState)) (t := s) (p := 48) (q := entry s 3+8)).mp
    simp only [Kit.key,Prod.mk.injEq,UInt64.add_assoc,UInt64.reduceAdd]
    exact ⟨r0,r1,r2,r3⟩

end FarmAudit.Guard.Opening
