import FarmAudit.PayClock
namespace FarmAudit.Guard.Pay
open LeanSVM Spec Spec.Built FarmSafety Parser
private theorem input_farm_word (ag : InputAgrees s e) (off : UInt64) (bound : off.toNat ≤ 240) :
    e.readU64 (entry s 0+off) = s.readU64 (entry s 0+off) := by
  apply Kit.readU64_congr
  intro j hj
  apply ag
  have small := UInt64.lt_iff_toNat_lt.mp hj
  change j.toNat < 8 at small
  rw [LeanFarms.entry_zero,UInt64.toNat_add,UInt64.toNat_add]
  change 0x400000000 ≤ ((0x400000008+off.toNat)%(2^64)+j.toNat)%(2^64)
  omega

theorem prepare_accrual (state : ClockState s m) (wire : Wire s m.env) (pd : m.reg 8 = paid s) : ∃ n v, Run n m v ∧ AccrualState s v ∧ Wire s v.env ∧ v.reg 8 = paid s := by
  obtain ⟨r,pc,fs,e⟩ := m
  obtain ⟨pcEq,returns,slot,farm,pos,sp,ag,handler⟩ := state
  change pc = 826 at pcEq
  subst pc
  have p := Run.zero (Mach.mk r 826 fs e)
  let r826 := Spec.set r 2 (s.readU64 (entry s 0+168))
  have p826 : Run _ _ ⟨r826,827,fs,e⟩ := p.snoc (loadWord 826 2 6 _ _ _ _ _ _ lean_farms_826 (congrArg (· + 168) farm) (input_farm_word ag _ (by decide)))
  let r827 := Spec.set r826 3 (s.readU64 (entry s 0+184))
  have p827 : Run _ _ ⟨r827,828,fs,e⟩ := p826.snoc (loadWord 827 3 6 _ _ _ _ _ _ lean_farms_827 (congrArg (· + 184) farm) (input_farm_word ag _ (by decide)))
  let r828 := Spec.set r827 0 (s.readU64 (entry s 0+200))
  have p828 : Run _ _ ⟨r828,829,fs,e⟩ := p827.snoc (loadWord 828 0 6 _ _ _ _ _ _ lean_farms_828 (congrArg (· + 200) farm) (input_farm_word ag _ (by decide)))
  have a829 : r828 10+0xfffffffffffffec0 = 0x200001ec0 := by change r 10+_ = _; rw [show r 10 = _ from sp]; decide
  obtain ⟨e829,st829,ag829,wr829,away829⟩ := spillFrame 829 10 0 r828 fs _ _ (s.readU64 (entry s 0+200)) e lean_farms_829 a829 rfl ag (by decide)
  have p829 := p828.snoc st829
  let r830 := Spec.set r828 9 (s.readU64 (entry s 0+208))
  have p830 : Run _ _ ⟨r830,831,fs,e829⟩ := p829.snoc (loadWord 830 9 6 _ _ _ _ _ _ lean_farms_830 (congrArg (· + 208) farm) (input_farm_word ag829 _ (by decide)))
  let r831 := Spec.set r830 0 (s.readU64 (entry s 0+216))
  have p831 : Run _ _ ⟨r831,832,fs,e829⟩ := p830.snoc (loadWord 831 0 6 _ _ _ _ _ _ lean_farms_831 (congrArg (· + 216) farm) (input_farm_word ag829 _ (by decide)))
  have a832 : r831 10+0xfffffffffffffeb0 = 0x200001eb0 := by change r 10+_ = _; rw [show r 10 = _ from sp]; decide
  obtain ⟨e832,st832,ag832,wr832,away832⟩ := spillFrame 832 10 0 r831 fs _ _ (s.readU64 (entry s 0+216)) e829 lean_farms_832 a832 rfl ag829 (by decide)
  have p832 := p831.snoc st832
  let r833 := Spec.set r831 0 (s.readU64 (entry s 0+224))
  have p833 : Run _ _ ⟨r833,834,fs,e832⟩ := p832.snoc (loadWord 833 0 6 _ _ _ _ _ _ lean_farms_833 (congrArg (· + 224) farm) (input_farm_word ag832 _ (by decide)))
  have a834 : r833 10+0xfffffffffffffea8 = 0x200001ea8 := by change r 10+_ = _; rw [show r 10 = _ from sp]; decide
  obtain ⟨e834,st834,ag834,wr834,away834⟩ := spillFrame 834 10 0 r833 fs _ _ (s.readU64 (entry s 0+224)) e832 lean_farms_834 a834 rfl ag832 (by decide)
  have p834 := p833.snoc st834
  have last : e834.readU64 0x200001ec0 = s.readU64 (entry s 0+200) := by
    rw [away834 _ (by unfold Far; decide),away832 _ (by unfold Far; decide)]; exact wr829
  have high : e834.readU64 0x200001eb0 = s.readU64 (entry s 0+216) :=
    (away834 _ (by unfold Far; decide)).trans wr832
  have w : Wire s e834 := by
    intro i
    iterate 3 first | rw [away834 _ (by cases i <;> unfold Far <;> decide)]
                    | rw [away832 _ (by cases i <;> unfold Far <;> decide)]
                    | rw [away829 _ (by cases i <;> unfold Far <;> decide)]
    exact wire i
  have step839 : ∃ n t, Run n ⟨r833,835,fs,e834⟩ ⟨r833,839,fs,t⟩ ∧ InputAgrees s t ∧
      t.readU64 0x200001ea0 = effectiveSlot s ∧ t.readU64 0x200001ec0 = s.readU64 (entry s 0+200) ∧
      t.readU64 0x200001ea8 = s.readU64 (entry s 0+224) ∧
      t.readU64 0x200001eb0 = s.readU64 (entry s 0+216) ∧ Wire s t := by
    by_cases lt : s.slot < s.readU64 (entry s 0+184)
    · have tst : jumpTaken 160 (r833 1) (r833 3) = true := by
        change decide (r 1 < s.readU64 (entry s 0+184)) = _
        rw [show r 1 = _ from slot]; exact decide_eq_true lt
      have start : Run 1 _ ⟨r833,838,fs,e834⟩ := (Run.zero (Mach.mk r833 835 fs e834)).snoc (by simp only [step,lean_farms_835,Src.get,ite_true,tst] <;> rfl)
      obtain ⟨t,st,atInput,value,away⟩ := spillFrame 838 10 1 r833 fs _ 0x200001ea0 s.slot e834 lean_farms_838
        (by change r 10+_ = _; rw [show r 10 = _ from sp]; decide) slot ag834 (by decide)
      have tail := start.snoc st
      exact ⟨_,t,tail,atInput,by simpa [effectiveSlot,lt] using value,(away _ (by unfold Far; decide)).trans last,
        (away _ (by unfold Far; decide)).trans wr834,(away _ (by unfold Far; decide)).trans high,fun i => (away _ (by cases i <;> unfold Far <;> decide)).trans (w i)⟩
    · have tst : jumpTaken 160 (r833 1) (r833 3) = false := by
        change decide (r 1 < s.readU64 (entry s 0+184)) = _
        rw [show r 1 = _ from slot]; exact decide_eq_false lt
      have start : Run 1 _ ⟨r833,836,fs,e834⟩ := (Run.zero (Mach.mk r833 835 fs e834)).snoc (by simp only [step,lean_farms_835,Src.get,ite_true,tst] <;> rfl)
      obtain ⟨t,st,atInput,value,away⟩ := spillFrame 836 10 3 r833 fs _ 0x200001ea0 (s.readU64 (entry s 0+184)) e834 lean_farms_836
        (by change r 10+_ = _; rw [show r 10 = _ from sp]; decide) rfl ag834 (by decide)
      have tail := start.snoc st
      have more : Run 3 _ ⟨r833,839,fs,t⟩ := tail.snoc (by simp only [step,Nat.reduceAdd,lean_farms_837])
      exact ⟨_,t,more,atInput,by simpa [effectiveSlot,lt] using value,(away _ (by unfold Far; decide)).trans last,
        (away _ (by unfold Far; decide)).trans wr834,(away _ (by unfold Far; decide)).trans high,fun i => (away _ (by cases i <;> unfold Far <;> decide)).trans (w i)⟩
  obtain ⟨_,t,more,inputs,value,prev,total,hi,wt⟩ := step839
  have path := run_append p834 more
  let u := Spec.set r833 0 (effectiveSlot s)
  have p839 : Run _ _ ⟨u,840,fs,t⟩ := path.snoc (loadWord 839 0 10 _ 0x200001ea0 _ _ _ _ lean_farms_839
    (by change r 10+_ = _; rw [show r 10 = _ from sp]; decide) value)
  let v := Spec.set u 5 (s.readU64 (entry s 0+200))
  have p840 : Run _ _ ⟨v,841,fs,t⟩ := p839.snoc (loadWord 840 5 10 _ 0x200001ec0 _ _ _ _ lean_farms_840
    (by change r 10+_ = _; rw [show r 10 = _ from sp]; decide) prev)
  exact ⟨_,_,p840,⟨⟨rfl,rfl,rfl,rfl,farm,pos,sp,inputs,(run_keeps_handler p840).trans handler⟩,value,prev,total,hi,rfl,returns⟩,wt,pd⟩
end FarmAudit.Guard.Pay
