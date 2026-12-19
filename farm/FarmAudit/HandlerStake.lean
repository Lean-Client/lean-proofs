import FarmAudit.HandlerInterface
namespace FarmAudit.Parser
open LeanSVM Spec Spec.Built FarmSafety
theorem pack_stake (abi : PackInputs s e r) (agree : InputAgrees s e) (cur : r 9 = entry s (count s)) (laid : InputLaidOut s) :
    ∃ m, Run 16 ⟨r,152,[],e⟩ m ∧ HandlerABI .stake s m := by
  have path := Run.zero (Mach.mk r 152 [] e)
  have addr152 : r 9 + 9 = (dataPtr s+1) := by rw [cur]; unfold dataPtr; rw [UInt64.add_assoc]; rfl
  have val152 : e.readU64 (dataPtr s+1) = (s.readU64 (dataPtr s+1)) := by exact extra_ix_word laid agree
  let r152 := set r 1 (s.readU64 (dataPtr s+1))
  have p152 : Run _ _ ⟨r152,153,[],e⟩ := path.snoc (loadWord 152 1 9 _ _ _ r [] e lean_farms_152 addr152 val152)
  let r153 := set r152 2 (r152 10)
  have p153 : Run _ _ ⟨r153,154,[],e⟩ := p152.snoc (movReg 153 2 10 _ _ _ lean_farms_153)
  have addr154 : r153 2 + 0xffffffffffffffd8 = 0x200000fd8 := by change r 10 + _ = _; rw [abi.sp]; decide
  let r154 := set r153 2 0x200000fd8
  have p154 : Run _ _ ⟨r154,155,[],e⟩ := p153.snoc (addImm 154 2 _ _ r153 [] e lean_farms_154 addr154)
  have sp155 : r154 10 = 0x200001000 := abi.sp
  have addr155 : r154 10 + 0xffffffffffffffd8 = 0x200000fd8 := by rw [sp155]; decide
  obtain ⟨e155,step155,agree155,wrote155,away155⟩ := spillFrame 155 10 8 r154 [] _ _ (entry s 4) e lean_farms_155 addr155 (abi.vault) agree (by decide)
  have p155 : Run _ _ ⟨r154,156,[],e155⟩ := p154.snoc (step155)
  have sp156 : r154 10 = 0x200001000 := abi.sp
  have addr156 : r154 10 + 0xffffffffffffffe0 = 0x200000fe0 := by rw [sp156]; decide
  obtain ⟨e156,step156,agree156,wrote156,away156⟩ := spillFrame 156 10 6 r154 [] _ _ (entry s 5) e155 lean_farms_156 addr156 (abi.mint) agree155 (by decide)
  have p156 : Run _ _ ⟨r154,157,[],e156⟩ := p155.snoc (step156)
  have sp157 : r154 10 = 0x200001000 := abi.sp
  have addr157 : r154 10 + 0xffffffffffffff90 = 0x200000f90 := by rw [sp157]; decide
  have val157 : e156.readU64 0x200000f90 = (entry s 7) := by rw [away156 _ (by unfold Far; decide)]; rw [away155 _ (by unfold Far; decide)]; exact abi.token
  let r157 := set r154 0 (entry s 7)
  have p157 : Run _ _ ⟨r157,158,[],e156⟩ := p156.snoc (loadWord 157 0 10 _ _ _ r154 [] e156 lean_farms_157 addr157 val157)
  have sp158 : r157 10 = 0x200001000 := abi.sp
  have addr158 : r157 10 + 0xffffffffffffffe8 = 0x200000fe8 := by rw [sp158]; decide
  obtain ⟨e158,step158,agree158,wrote158,away158⟩ := spillFrame 158 10 0 r157 [] _ _ (entry s 7) e156 lean_farms_158 addr158 (rfl) agree156 (by decide)
  have p158 : Run _ _ ⟨r157,159,[],e158⟩ := p157.snoc (step158)
  have sp159 : r157 10 = 0x200001000 := abi.sp
  have addr159 : r157 10 + 0xffffffffffffffc0 = 0x200000fc0 := by rw [sp159]; decide
  have val159 : e158.readU64 0x200000fc0 = (dataPtr s + dataLen s) := by rw [away158 _ (by unfold Far; decide)]; rw [away156 _ (by unfold Far; decide)]; rw [away155 _ (by unfold Far; decide)]; exact abi.pid
  let r159 := set r157 0 (dataPtr s + dataLen s)
  have p159 : Run _ _ ⟨r159,160,[],e158⟩ := p158.snoc (loadWord 159 0 10 _ _ _ r157 [] e158 lean_farms_159 addr159 val159)
  have sp160 : r159 10 = 0x200001000 := abi.sp
  have addr160 : r159 10 + 0xfffffffffffffff0 = 0x200000ff0 := by rw [sp160]; decide
  obtain ⟨e160,step160,agree160,wrote160,away160⟩ := spillFrame 160 10 0 r159 [] _ _ (dataPtr s + dataLen s) e158 lean_farms_160 addr160 (rfl) agree158 (by decide)
  have p160 : Run _ _ ⟨r159,161,[],e160⟩ := p159.snoc (step160)
  have sp161 : r159 10 = 0x200001000 := abi.sp
  have addr161 : r159 10 + 0xfffffffffffffff8 = 0x200000ff8 := by rw [sp161]; decide
  obtain ⟨e161,step161,agree161,wrote161,away161⟩ := spillFrame 161 10 1 r159 [] _ _ (s.readU64 (dataPtr s+1)) e160 lean_farms_161 addr161 (rfl) agree160 (by decide)
  have p161 : Run _ _ ⟨r159,162,[],e161⟩ := p160.snoc (step161)
  have sp162 : r159 10 = 0x200001000 := abi.sp
  have addr162 : r159 10 + 0xffffffffffffffb8 = 0x200000fb8 := by rw [sp162]; decide
  have val162 : e161.readU64 0x200000fb8 = (entry s 0) := by rw [away161 _ (by unfold Far; decide)]; rw [away160 _ (by unfold Far; decide)]; rw [away158 _ (by unfold Far; decide)]; rw [away156 _ (by unfold Far; decide)]; rw [away155 _ (by unfold Far; decide)]; exact abi.farm
  let r162 := set r159 1 (entry s 0)
  have p162 : Run _ _ ⟨r162,163,[],e161⟩ := p161.snoc (loadWord 162 1 10 _ _ _ r159 [] e161 lean_farms_162 addr162 val162)
  have sp163 : r162 10 = 0x200001000 := abi.sp
  have addr163 : r162 10 + 0xffffffffffffffa0 = 0x200000fa0 := by rw [sp163]; decide
  have val163 : e161.readU64 0x200000fa0 = (entry s 2) := by rw [away161 _ (by unfold Far; decide)]; rw [away160 _ (by unfold Far; decide)]; rw [away158 _ (by unfold Far; decide)]; rw [away156 _ (by unfold Far; decide)]; rw [away155 _ (by unfold Far; decide)]; exact abi.owner
  let r163 := set r162 3 (entry s 2)
  have p163 : Run _ _ ⟨r163,164,[],e161⟩ := p162.snoc (loadWord 163 3 10 _ _ _ r162 [] e161 lean_farms_163 addr163 val163)
  have sp164 : r163 10 = 0x200001000 := abi.sp
  have addr164 : r163 10 + 0xffffffffffffffb0 = 0x200000fb0 := by rw [sp164]; decide
  have val164 : e161.readU64 0x200000fb0 = (entry s 3) := by rw [away161 _ (by unfold Far; decide)]; rw [away160 _ (by unfold Far; decide)]; rw [away158 _ (by unfold Far; decide)]; rw [away156 _ (by unfold Far; decide)]; rw [away155 _ (by unfold Far; decide)]; exact abi.dest
  let r164 := set r163 4 (entry s 3)
  have p164 : Run _ _ ⟨r164,165,[],e161⟩ := p163.snoc (loadWord 164 4 10 _ _ _ r163 [] e161 lean_farms_164 addr164 val164)
  let r165 := set r164 5 (r164 2)
  have p165 : Run _ _ ⟨r165,166,[],e161⟩ := p164.snoc (movReg 165 5 2 _ _ _ lean_farms_165)
  have sp166 : r165 10 = 0x200001000 := abi.sp
  have addr166 : r165 10 + 0xffffffffffffff98 = 0x200000f98 := by rw [sp166]; decide
  have val166 : e161.readU64 0x200000f98 = (entry s 1) := by rw [away161 _ (by unfold Far; decide)]; rw [away160 _ (by unfold Far; decide)]; rw [away158 _ (by unfold Far; decide)]; rw [away156 _ (by unfold Far; decide)]; rw [away155 _ (by unfold Far; decide)]; exact abi.pos
  let r166 := set r165 2 (entry s 1)
  have p166 : Run _ _ ⟨r166,167,[],e161⟩ := p165.snoc (loadWord 166 2 10 _ _ _ r165 [] e161 lean_farms_166 addr166 val166)
  let callee := Mach.mk (set r166 10 (r166 10+4096)) 1212 [⟨r166 6,r166 7,r166 8,r166 9,r166 10,168⟩] e161
  have last : Run _ _ callee := p166.snoc (by simp only [step,lean_farms_167]; rfl)
  have regsp : r166 10 = 0x200001000 := abi.sp
  have top : r166 10 + 4096 = 0x200002000 := by rw [regsp]; decide
  refine ⟨callee,last,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,top,?_,agree161⟩⟩
  change stackArgs _ s e161
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [away161 _ (by unfold Far; decide)]; rw [away160 _ (by unfold Far; decide)]; rw [away158 _ (by unfold Far; decide)]; rw [away156 _ (by unfold Far; decide)]; exact wrote155
  · rw [away161 _ (by unfold Far; decide)]; rw [away160 _ (by unfold Far; decide)]; rw [away158 _ (by unfold Far; decide)]; exact wrote156
  · rw [away161 _ (by unfold Far; decide)]; rw [away160 _ (by unfold Far; decide)]; exact wrote158
  · rw [away161 _ (by unfold Far; decide)]; exact wrote160
  · exact wrote161
end FarmAudit.Parser
