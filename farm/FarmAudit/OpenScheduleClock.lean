import FarmAudit.OpenAtSchedule
namespace FarmAudit.Guard.Opening
open LeanSVM Spec Spec.Built FarmSafety Parser
abbrev rate (s : SvmState) := s.readU64 (dataPtr s+2)
abbrev begins (s : SvmState) := s.readU64 (dataPtr s+10)
abbrev ends (s : SvmState) := s.readU64 (dataPtr s+18)
abbrev bump (s : SvmState) := (s.readU8 (dataPtr s+1)).toUInt64
abbrev decimals (s : SvmState) := (s.readU8 (entry s 4+132)).toUInt64
def scheduleWrites (s : SvmState) : List StackWrite :=
  [.word 0x200001f08 (decimals s),.word 0x200001f18 (ends s),.word 0x200001f10 (begins s),.word 0x200001f20 (bump s)]
def clockWrites (e : SvmState) : List StackWrite :=
  [.word 0x200001ff8 e.unixTimestamp,.word 0x200001ff0 e.leaderScheduleEpoch,.word 0x200001fe8 e.epoch,
   .word 0x200001fe0 e.epochStartTimestamp,.word 0x200001fd8 e.slot]
abbrev parameters (s e : SvmState) := image e (scheduleWrites s)
abbrev withClock (s e : SvmState) := image (parameters s e) (clockWrites (parameters s e))

private theorem data_word (hm : Machine s pid) (ag : InputAgrees s t) (o : UInt64) (sm : o.toNat ≤ 18) :
    t.readU64 (dataPtr s+o) = s.readU64 (dataPtr s+o) := by
  unfold dataPtr; rw [UInt64.add_assoc]
  apply input_word ag (hm.laid.2 _ (Nat.le_refl _)).1
  rw [UInt64.toNat_add]; change (8+o.toNat)%_ ≤ 80; omega

private theorem clock_step (r : Nat → UInt64) (a : r 1 = 0x200001fd8) :
    step lean_farms.insns ⟨r,1832,fs,e⟩ = .running ⟨Spec.set r 0 0,1833,fs,image e (clockWrites e)⟩ := by
  simp only [step,lean_farms_1832]
  rw [show syscall 0xd56b5fe9 r e = some (0,image e (clockWrites e)) by simp [syscall,sysGetClock,a,clockWrites,image,StackWrite.put]]

structure AtBudget (s e : SvmState) (r : Nat → UInt64) : Prop where
  slot : r 1 = s.slot
  startTime : r 5 = begins s
  rateWord : r 7 = rate s
  farm : r 6 = entry s 0
  stake : r 8 = entry s 7
  reward : r 9 = entry s 3
  stack : r 10 = 0x200002000
  startWord : e.readU64 0x200001f10 = begins s
  endWord : e.readU64 0x200001f18 = ends s

theorem clock_path (hm : Machine s pid) (full : Full s 4) (ag : InputAgrees s e) (slot : e.slot = s.slot)
    (r : Nat → UInt64) (sp : r 10 = 0x200002000) (saved : Saved .openFarm s e (r 6) (r 7) (r 8) (r 9)) :
    ∃ u, Run 20 ⟨r,1816,[f],e⟩ ⟨u,1836,[f],withClock s e⟩ ∧ AtBudget s (withClock s e) u := by
  obtain ⟨farm,rv,sv,_,_,mint,_,_,data_⟩ := saved
  have low (xs : List StackWrite) (h : lowWrites xs = true) : InputAgrees s (image e xs) :=
    fun a ha => (image_agrees e xs h a ha).trans (ag a ha)
  have region : InRegion (entry s 4) := (hm.laid.2 _ (Nat.le_of_lt full.1)).1
  have hb : e.readU8 (dataPtr s+1) = s.readU8 (dataPtr s+1) := by
    unfold dataPtr; rw [UInt64.add_assoc]
    exact input_flag ag (hm.laid.2 _ (Nat.le_refl _)).1 (8+1) (by decide)
  let p0 := Run.zero (Mach.mk r 1816 [f] e)
  let r1816 := Spec.set r 0 (dataPtr s)
  have p1 : Run 1 _ ⟨r1816,1817,[f],e⟩ := p0.snoc (step_load _ _ _ _ _ _ _ 0xffffffffffffff18 (0x200001f18) _ lean_farms_1816 (by change r 10+_ = _; rw [sp]; decide) (data_))
  let r1817 := Spec.set r1816 0 (bump s)
  have p2 : Run 2 _ ⟨r1817,1818,[f],e⟩ := p1.snoc (step_load _ _ _ _ _ _ _ 1 (dataPtr s+1) _ lean_farms_1817 (rfl) (congrArg UInt8.toUInt64 hb))
  let ws1818 : List StackWrite := .word 0x200001f20 (bump s) :: ([] : List StackWrite)
  let e1818 := image e ws1818
  have p3 : Run 3 _ ⟨r1817,1819,[f],e1818⟩ := p2.snoc (step_store _ _ _ _ _ _ _ 0xffffffffffffff20 0x200001f20 _ lean_farms_1818 (by change r 10+_ = _; rw [sp]; decide) rfl)
  let r1819 := Spec.set r1817 7 (dataPtr s)
  have p4 : Run 4 _ ⟨r1819,1820,[f],e1818⟩ := p3.snoc (step_load _ _ _ _ _ _ _ 0xffffffffffffff18 (0x200001f18) _ lean_farms_1819 (by change r 10+_ = _; rw [sp]; decide) ((image_word e 0x200001f18 ws1818 rfl).trans data_))
  let r1820 := Spec.set r1819 7 (rate s)
  have p5 : Run 5 _ ⟨r1820,1821,[f],e1818⟩ := p4.snoc (step_load _ _ _ _ _ _ _ 2 (dataPtr s+2) _ lean_farms_1820 (rfl) (data_word hm (low ws1818 rfl) 2 (by decide)))
  let r1821 := Spec.set r1820 0 (dataPtr s)
  have p6 : Run 6 _ ⟨r1821,1822,[f],e1818⟩ := p5.snoc (step_load _ _ _ _ _ _ _ 0xffffffffffffff18 (0x200001f18) _ lean_farms_1821 (by change r 10+_ = _; rw [sp]; decide) ((image_word e 0x200001f18 ws1818 rfl).trans data_))
  let r1822 := Spec.set r1821 0 (begins s)
  have p7 : Run 7 _ ⟨r1822,1823,[f],e1818⟩ := p6.snoc (step_load _ _ _ _ _ _ _ 10 (dataPtr s+10) _ lean_farms_1822 (rfl) (data_word hm (low ws1818 rfl) 10 (by decide)))
  let ws1823 : List StackWrite := .word 0x200001f10 (begins s) :: ws1818
  let e1823 := image e ws1823
  have p8 : Run 8 _ ⟨r1822,1824,[f],e1823⟩ := p7.snoc (step_store _ _ _ _ _ _ _ 0xffffffffffffff10 0x200001f10 _ lean_farms_1823 (by change r 10+_ = _; rw [sp]; decide) rfl)
  let r1824 := Spec.set r1822 0 (dataPtr s)
  have p9 : Run 9 _ ⟨r1824,1825,[f],e1823⟩ := p8.snoc (step_load _ _ _ _ _ _ _ 0xffffffffffffff18 (0x200001f18) _ lean_farms_1824 (by change r 10+_ = _; rw [sp]; decide) ((image_word e 0x200001f18 ws1823 rfl).trans data_))
  let r1825 := Spec.set r1824 0 (ends s)
  have p10 : Run 10 _ ⟨r1825,1826,[f],e1823⟩ := p9.snoc (step_load _ _ _ _ _ _ _ 18 (dataPtr s+18) _ lean_farms_1825 (rfl) (data_word hm (low ws1823 rfl) 18 (by decide)))
  let ws1826 : List StackWrite := .word 0x200001f18 (ends s) :: ws1823
  let e1826 := image e ws1826
  have p11 : Run 11 _ ⟨r1825,1827,[f],e1826⟩ := p10.snoc (step_store _ _ _ _ _ _ _ 0xffffffffffffff18 0x200001f18 _ lean_farms_1826 (by change r 10+_ = _; rw [sp]; decide) rfl)
  let r1827 := Spec.set r1825 0 (entry s 4)
  have p12 : Run 12 _ ⟨r1827,1828,[f],e1826⟩ := p11.snoc (step_load _ _ _ _ _ _ _ 0xffffffffffffff28 (0x200001f28) _ lean_farms_1827 (by change r 10+_ = _; rw [sp]; decide) ((image_word e 0x200001f28 ws1826 rfl).trans mint))
  let r1828 := Spec.set r1827 0 (decimals s)
  have p13 : Run 13 _ ⟨r1828,1829,[f],e1826⟩ := p12.snoc (step_load _ _ _ _ _ _ _ 132 (entry s 4+132) _ lean_farms_1828 (rfl) (congrArg UInt8.toUInt64 (input_flag (low ws1826 rfl) region 132 (by decide))))
  let ws1829 : List StackWrite := .word 0x200001f08 (decimals s) :: ws1826
  let e1829 := image e ws1829
  have p14 : Run 14 _ ⟨r1828,1830,[f],e1829⟩ := p13.snoc (step_store _ _ _ _ _ _ _ 0xffffffffffffff08 0x200001f08 _ lean_farms_1829 (by change r 10+_ = _; rw [sp]; decide) rfl)
  let v := Spec.set r1828 1 (r 10)
  have p15 : Run 15 _ ⟨v,1831,[f],parameters s e⟩ := p14.snoc (movReg _ _ _ _ _ _ lean_farms_1830)
  let w := Spec.set v 1 0x200001fd8
  have p16 : Run 16 _ ⟨w,1832,[f],parameters s e⟩ := p15.snoc (addImm _ _ _ _ _ _ _ lean_farms_1831 (by change r 10+_ = _; rw [sp]; decide))
  let q := Spec.set w 0 0
  have p17 : Run 17 _ ⟨q,1833,[f],withClock s e⟩ := p16.snoc (clock_step _ rfl)
  let z := Spec.set q 1 0
  have p18 : Run 18 _ ⟨z,1834,[f],withClock s e⟩ := p17.snoc (movReg _ _ _ _ _ _ lean_farms_1833)
  have slotW : (withClock s e).readU64 0x200001fd8 = s.slot :=
    (image_word (parameters s e) _ (clockWrites _) rfl).trans slot
  have startW : (withClock s e).readU64 0x200001f10 = begins s :=
    (image_word (parameters s e) _ (clockWrites _) rfl).trans (image_word e _ (scheduleWrites s) rfl)
  have endW : (withClock s e).readU64 0x200001f18 = ends s :=
    (image_word (parameters s e) _ (clockWrites _) rfl).trans (image_word e _ (scheduleWrites s) rfl)
  let v1 := Spec.set z 1 s.slot
  have p19 : Run 19 _ ⟨v1,1835,[f],withClock s e⟩ := p18.snoc (step_load z [f] (withClock s e) 1834 8 1 10 0xffffffffffffffd8 0x200001fd8 s.slot lean_farms_1834 (by change r 10+_ = _; rw [sp]; decide) slotW)
  let v2 := Spec.set v1 5 (begins s)
  have p20 : Run 20 _ ⟨v2,1836,[f],withClock s e⟩ := p19.snoc (step_load v1 [f] (withClock s e) 1835 8 5 10 0xffffffffffffff10 0x200001f10 (begins s) lean_farms_1835 (by change r 10+_ = _; rw [sp]; decide) startW)
  exact ⟨v2,p20,rfl,rfl,rfl,farm,sv,rv,sp,startW,endW⟩

end FarmAudit.Guard.Opening
