import FarmAudit.StakeClockRead
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser

theorem window_fields (r : Nat → UInt64) (w : WindowRegs s r) (now : r 1 = s.slot)
    (ag : InputAgrees s e) :
    ∃ u, Run 10 ⟨r,1276,fs,withClock s e fresh⟩ ⟨u,1286,fs,withFields s e fresh⟩ ∧
      WindowRegs s u ∧ u 1 = s.slot ∧ u 2 = farmRate s ∧ u 3 = s.readU64 (entry s 0+184) := by
  let base := withClock s e fresh
  have a0 : InputAgrees s base := stack_inputs (stack_inputs ag (prepWrites s fresh) rfl) (clockWrites e) rfl
  have p := Run.zero (Mach.mk r 1276 fs base)
  let r1276 := Spec.set r 2 (s.readU64 (entry s 0+168))
  have p1276 : Run 1 _ ⟨r1276,1277,fs,base⟩ := p.snoc (loadWord _ _ _ _ _ _ _ _ _ lean_farms_1276
    (congrArg (· + 168) w.farm) (input_farm a0 _ (by decide)))
  let r1277 := Spec.set r1276 3 (s.readU64 (entry s 0+184))
  have p1277 : Run 2 _ ⟨r1277,1278,fs,base⟩ := p1276.snoc (loadWord _ _ _ _ _ _ _ _ _ lean_farms_1277
    (congrArg (· + 184) w.farm) (input_farm a0 _ (by decide)))
  let r1278 := Spec.set r1277 0 (s.readU64 (entry s 0+200))
  have p1278 : Run 3 _ ⟨r1278,1279,fs,base⟩ := p1277.snoc (loadWord _ _ _ _ _ _ _ _ _ lean_farms_1278
    (congrArg (· + 200) w.farm) (input_farm a0 _ (by decide)))
  let e1279 := base.writeU64 0x200001f50 (s.readU64 (entry s 0+200))
  have p1279 : Run 4 _ ⟨r1278,1280,fs,e1279⟩ := p1278.snoc (storeWord _ _ _ _ _ _ _ _ _ lean_farms_1279
    (by change r 10+_ = _; rw [w.stack]; decide) rfl)
  have a1279 : InputAgrees s e1279 := input_spill a0 _ _ (by decide)
  let r1280 := Spec.set r1278 0 (s.readU64 (entry s 0+208))
  have p1280 : Run 5 _ ⟨r1280,1281,fs,e1279⟩ := p1279.snoc (loadWord _ _ _ _ _ _ _ _ _ lean_farms_1280
    (congrArg (· + 208) w.farm) (input_farm a1279 _ (by decide)))
  let e1281 := e1279.writeU64 0x200001f48 (s.readU64 (entry s 0+208))
  have p1281 : Run 6 _ ⟨r1280,1282,fs,e1281⟩ := p1280.snoc (storeWord _ _ _ _ _ _ _ _ _ lean_farms_1281
    (by change r 10+_ = _; rw [w.stack]; decide) rfl)
  have a1281 : InputAgrees s e1281 := input_spill a1279 _ _ (by decide)
  let r1282 := Spec.set r1280 0 (s.readU64 (entry s 0+216))
  have p1282 : Run 7 _ ⟨r1282,1283,fs,e1281⟩ := p1281.snoc (loadWord _ _ _ _ _ _ _ _ _ lean_farms_1282
    (congrArg (· + 216) w.farm) (input_farm a1281 _ (by decide)))
  let e1283 := e1281.writeU64 0x200001f40 (s.readU64 (entry s 0+216))
  have p1283 : Run 8 _ ⟨r1282,1284,fs,e1283⟩ := p1282.snoc (storeWord _ _ _ _ _ _ _ _ _ lean_farms_1283
    (by change r 10+_ = _; rw [w.stack]; decide) rfl)
  have a1283 : InputAgrees s e1283 := input_spill a1281 _ _ (by decide)
  let r1284 := Spec.set r1282 0 (s.readU64 (entry s 0+224))
  have p1284 : Run 9 _ ⟨r1284,1285,fs,e1283⟩ := p1283.snoc (loadWord _ _ _ _ _ _ _ _ _ lean_farms_1284
    (congrArg (· + 224) w.farm) (input_farm a1283 _ (by decide)))
  let e1285 := e1283.writeU64 0x200001f38 (s.readU64 (entry s 0+224))
  have p1285 : Run 10 _ ⟨r1284,1286,fs,e1285⟩ := p1284.snoc (storeWord _ _ _ _ _ _ _ _ _ lean_farms_1285
    (by change r 10+_ = _; rw [w.stack]; decide) rfl)
  exact ⟨_,p1285,⟨w.farm,w.position,w.user,w.amount,w.stack⟩,now,rfl,rfl⟩

theorem select_window (r : Nat → UInt64) (w : WindowRegs s r) (now : r 1 = s.slot)
    (rate : r 2 = farmRate s) (ending : r 3 = s.readU64 (entry s 0+184)) :
    ∃ n u, Run n ⟨r,1286,fs,withFields s e fresh⟩ ⟨u,1292,fs,withWindow s e fresh⟩ ∧
      WindowRegs s u ∧ u 0 = effectiveSlot s ∧ u 5 = farmLast s ∧ u 2 = farmRate s := by
  let base := withFields s e fresh
  have select : ∃ n, Run n ⟨r,1286,fs,base⟩ ⟨r,1290,fs,withWindow s e fresh⟩ := by
    by_cases lt : s.slot < s.readU64 (entry s 0+184)
    · have taken : jumpTaken 160 (r 1) (r 3) = true := by change decide (_ < _) = _; rw [now,ending]; exact decide_eq_true lt
      have p : Run 1 _ ⟨r,1289,fs,base⟩ := (Run.zero (Mach.mk r 1286 fs base)).snoc (by simp only [step,lean_farms_1286,Src.get,ite_true,taken] <;> rfl)
      exact ⟨_,p.snoc (storeWord _ _ _ _ _ _ _ _ _ lean_farms_1289 (by rw [w.stack]; decide) (by simpa [effectiveSlot,lt] using now))⟩
    · have taken : jumpTaken 160 (r 1) (r 3) = false := by change decide (_ < _) = _; rw [now,ending]; exact decide_eq_false lt
      have p : Run 1 _ ⟨r,1287,fs,base⟩ := (Run.zero (Mach.mk r 1286 fs base)).snoc (by simp only [step,lean_farms_1286,Src.get,ite_true,taken] <;> rfl)
      have q : Run 2 _ ⟨r,1288,fs,withWindow s e fresh⟩ := p.snoc (storeWord _ _ _ _ _ _ _ _ _ lean_farms_1287
        (by rw [w.stack]; decide) (by simpa [effectiveSlot,lt] using ending))
      exact ⟨_,q.snoc (by simp [step])⟩
  obtain ⟨_,p⟩ := select
  have last : (withWindow s e fresh).readU64 0x200001f50 = farmLast s :=
    (r64_w64_far (by unfold Far; decide : Far 0x200001f50 8 0x200001f30 8)).trans (image_word _ _ (savedWrites s) rfl)
  have cur := p.snoc (loadWord _ _ _ _ _ _ _ _ _ lean_farms_1290 (by rw [w.stack]; decide) (Kit.readU64_writeU64_same ..))
  have done_ := cur.snoc (loadWord _ _ _ _ _ _ _ _ _ lean_farms_1291 (by change r 10+_ = _; rw [w.stack]; decide) last)
  exact ⟨_,_,done_,⟨w.farm,w.position,w.user,w.amount,w.stack⟩,rfl,rfl,rate⟩

end FarmAudit.Guard.Staking
