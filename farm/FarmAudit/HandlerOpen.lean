import FarmAudit.HandlerInterface
namespace FarmAudit.Parser
open LeanSVM Spec Spec.Built FarmSafety
theorem pack_openFarm (abi : PackInputs s e r) (agree : InputAgrees s e) (ixPtr : e.readU64 0x200000fc8 = dataPtr s) :
    ∃ m, Run 18 ⟨r,173,[],e⟩ m ∧ HandlerABI .openFarm s m := by
  have path := Run.zero (Mach.mk r 173 [] e)
  let r173 := set r 1 (r 10)
  have p173 : Run _ _ ⟨r173,174,[],e⟩ := path.snoc (movReg 173 1 10 _ _ _ lean_farms_173)
  have addr174 : r173 1 + 0xffffffffffffffd0 = 0x200000fd0 := by change r 10 + _ = _; rw [abi.sp]; decide
  let r174 := set r173 1 0x200000fd0
  have p174 : Run _ _ ⟨r174,175,[],e⟩ := p173.snoc (addImm 174 1 _ _ r173 [] e lean_farms_174 addr174)
  have sp175 : r174 10 = 0x200001000 := abi.sp
  have addr175 : r174 10 + 0xffffffffffffffd0 = 0x200000fd0 := by rw [sp175]; decide
  obtain ⟨e175,step175,agree175,wrote175,away175⟩ := spillFrame 175 10 8 r174 [] _ _ (entry s 4) e lean_farms_175 addr175 (abi.vault) agree (by decide)
  have p175 : Run _ _ ⟨r174,176,[],e175⟩ := p174.snoc (step175)
  have sp176 : r174 10 = 0x200001000 := abi.sp
  have addr176 : r174 10 + 0xffffffffffffffd8 = 0x200000fd8 := by rw [sp176]; decide
  obtain ⟨e176,step176,agree176,wrote176,away176⟩ := spillFrame 176 10 6 r174 [] _ _ (entry s 5) e175 lean_farms_176 addr176 (abi.mint) agree175 (by decide)
  have p176 : Run _ _ ⟨r174,177,[],e176⟩ := p175.snoc (step176)
  have sp177 : r174 10 = 0x200001000 := abi.sp
  have addr177 : r174 10 + 0xffffffffffffffa8 = 0x200000fa8 := by rw [sp177]; decide
  have val177 : e176.readU64 0x200000fa8 = (entry s 6) := by rw [away176 _ (by unfold Far; decide)]; rw [away175 _ (by unfold Far; decide)]; exact abi.auth
  let r177 := set r174 0 (entry s 6)
  have p177 : Run _ _ ⟨r177,178,[],e176⟩ := p176.snoc (loadWord 177 0 10 _ _ _ r174 [] e176 lean_farms_177 addr177 val177)
  have sp178 : r177 10 = 0x200001000 := abi.sp
  have addr178 : r177 10 + 0xffffffffffffffe0 = 0x200000fe0 := by rw [sp178]; decide
  obtain ⟨e178,step178,agree178,wrote178,away178⟩ := spillFrame 178 10 0 r177 [] _ _ (entry s 6) e176 lean_farms_178 addr178 (rfl) agree176 (by decide)
  have p178 : Run _ _ ⟨r177,179,[],e178⟩ := p177.snoc (step178)
  have sp179 : r177 10 = 0x200001000 := abi.sp
  have addr179 : r177 10 + 0xffffffffffffff90 = 0x200000f90 := by rw [sp179]; decide
  have val179 : e178.readU64 0x200000f90 = (entry s 7) := by rw [away178 _ (by unfold Far; decide)]; rw [away176 _ (by unfold Far; decide)]; rw [away175 _ (by unfold Far; decide)]; exact abi.token
  let r179 := set r177 0 (entry s 7)
  have p179 : Run _ _ ⟨r179,180,[],e178⟩ := p178.snoc (loadWord 179 0 10 _ _ _ r177 [] e178 lean_farms_179 addr179 val179)
  have sp180 : r179 10 = 0x200001000 := abi.sp
  have addr180 : r179 10 + 0xffffffffffffffe8 = 0x200000fe8 := by rw [sp180]; decide
  obtain ⟨e180,step180,agree180,wrote180,away180⟩ := spillFrame 180 10 0 r179 [] _ _ (entry s 7) e178 lean_farms_180 addr180 (rfl) agree178 (by decide)
  have p180 : Run _ _ ⟨r179,181,[],e180⟩ := p179.snoc (step180)
  have sp181 : r179 10 = 0x200001000 := abi.sp
  have addr181 : r179 10 + 0xffffffffffffffc0 = 0x200000fc0 := by rw [sp181]; decide
  have val181 : e180.readU64 0x200000fc0 = (dataPtr s + dataLen s) := by rw [away180 _ (by unfold Far; decide)]; rw [away178 _ (by unfold Far; decide)]; rw [away176 _ (by unfold Far; decide)]; rw [away175 _ (by unfold Far; decide)]; exact abi.pid
  let r181 := set r179 0 (dataPtr s + dataLen s)
  have p181 : Run _ _ ⟨r181,182,[],e180⟩ := p180.snoc (loadWord 181 0 10 _ _ _ r179 [] e180 lean_farms_181 addr181 val181)
  have sp182 : r181 10 = 0x200001000 := abi.sp
  have addr182 : r181 10 + 0xfffffffffffffff0 = 0x200000ff0 := by rw [sp182]; decide
  obtain ⟨e182,step182,agree182,wrote182,away182⟩ := spillFrame 182 10 0 r181 [] _ _ (dataPtr s + dataLen s) e180 lean_farms_182 addr182 (rfl) agree180 (by decide)
  have p182 : Run _ _ ⟨r181,183,[],e182⟩ := p181.snoc (step182)
  have sp183 : r181 10 = 0x200001000 := abi.sp
  have addr183 : r181 10 + 0xffffffffffffffc8 = 0x200000fc8 := by rw [sp183]; decide
  have val183 : e182.readU64 0x200000fc8 = (dataPtr s) := by rw [away182 _ (by unfold Far; decide)]; rw [away180 _ (by unfold Far; decide)]; rw [away178 _ (by unfold Far; decide)]; rw [away176 _ (by unfold Far; decide)]; rw [away175 _ (by unfold Far; decide)]; exact ixPtr
  let r183 := set r181 0 (dataPtr s)
  have p183 : Run _ _ ⟨r183,184,[],e182⟩ := p182.snoc (loadWord 183 0 10 _ _ _ r181 [] e182 lean_farms_183 addr183 val183)
  have sp184 : r183 10 = 0x200001000 := abi.sp
  have addr184 : r183 10 + 0xfffffffffffffff8 = 0x200000ff8 := by rw [sp184]; decide
  obtain ⟨e184,step184,agree184,wrote184,away184⟩ := spillFrame 184 10 0 r183 [] _ _ (dataPtr s) e182 lean_farms_184 addr184 (rfl) agree182 (by decide)
  have p184 : Run _ _ ⟨r183,185,[],e184⟩ := p183.snoc (step184)
  have sp185 : r183 10 = 0x200001000 := abi.sp
  have addr185 : r183 10 + 0xffffffffffffff98 = 0x200000f98 := by rw [sp185]; decide
  have val185 : e184.readU64 0x200000f98 = (entry s 1) := by rw [away184 _ (by unfold Far; decide)]; rw [away182 _ (by unfold Far; decide)]; rw [away180 _ (by unfold Far; decide)]; rw [away178 _ (by unfold Far; decide)]; rw [away176 _ (by unfold Far; decide)]; rw [away175 _ (by unfold Far; decide)]; exact abi.pos
  let r185 := set r183 2 (entry s 1)
  have p185 : Run _ _ ⟨r185,186,[],e184⟩ := p184.snoc (loadWord 185 2 10 _ _ _ r183 [] e184 lean_farms_185 addr185 val185)
  have sp186 : r185 10 = 0x200001000 := abi.sp
  have addr186 : r185 10 + 0xffffffffffffffa0 = 0x200000fa0 := by rw [sp186]; decide
  have val186 : e184.readU64 0x200000fa0 = (entry s 2) := by rw [away184 _ (by unfold Far; decide)]; rw [away182 _ (by unfold Far; decide)]; rw [away180 _ (by unfold Far; decide)]; rw [away178 _ (by unfold Far; decide)]; rw [away176 _ (by unfold Far; decide)]; rw [away175 _ (by unfold Far; decide)]; exact abi.owner
  let r186 := set r185 3 (entry s 2)
  have p186 : Run _ _ ⟨r186,187,[],e184⟩ := p185.snoc (loadWord 186 3 10 _ _ _ r185 [] e184 lean_farms_186 addr186 val186)
  have sp187 : r186 10 = 0x200001000 := abi.sp
  have addr187 : r186 10 + 0xffffffffffffffb0 = 0x200000fb0 := by rw [sp187]; decide
  have val187 : e184.readU64 0x200000fb0 = (entry s 3) := by rw [away184 _ (by unfold Far; decide)]; rw [away182 _ (by unfold Far; decide)]; rw [away180 _ (by unfold Far; decide)]; rw [away178 _ (by unfold Far; decide)]; rw [away176 _ (by unfold Far; decide)]; rw [away175 _ (by unfold Far; decide)]; exact abi.dest
  let r187 := set r186 4 (entry s 3)
  have p187 : Run _ _ ⟨r187,188,[],e184⟩ := p186.snoc (loadWord 187 4 10 _ _ _ r186 [] e184 lean_farms_187 addr187 val187)
  let r188 := set r187 5 (r187 1)
  have p188 : Run _ _ ⟨r188,189,[],e184⟩ := p187.snoc (movReg 188 5 1 _ _ _ lean_farms_188)
  have sp189 : r188 10 = 0x200001000 := abi.sp
  have addr189 : r188 10 + 0xffffffffffffffb8 = 0x200000fb8 := by rw [sp189]; decide
  have val189 : e184.readU64 0x200000fb8 = (entry s 0) := by rw [away184 _ (by unfold Far; decide)]; rw [away182 _ (by unfold Far; decide)]; rw [away180 _ (by unfold Far; decide)]; rw [away178 _ (by unfold Far; decide)]; rw [away176 _ (by unfold Far; decide)]; rw [away175 _ (by unfold Far; decide)]; exact abi.farm
  let r189 := set r188 1 (entry s 0)
  have p189 : Run _ _ ⟨r189,190,[],e184⟩ := p188.snoc (loadWord 189 1 10 _ _ _ r188 [] e184 lean_farms_189 addr189 val189)
  let callee := Mach.mk (set r189 10 (r189 10+4096)) 1736 [⟨r189 6,r189 7,r189 8,r189 9,r189 10,191⟩] e184
  have last : Run _ _ callee := p189.snoc (by simp only [step,lean_farms_190]; rfl)
  have regsp : r189 10 = 0x200001000 := abi.sp
  have top : r189 10 + 4096 = 0x200002000 := by rw [regsp]; decide
  refine ⟨callee,last,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,top,?_,agree184⟩⟩
  change stackArgs _ s e184
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [away184 _ (by unfold Far; decide)]; rw [away182 _ (by unfold Far; decide)]; rw [away180 _ (by unfold Far; decide)]; rw [away178 _ (by unfold Far; decide)]; rw [away176 _ (by unfold Far; decide)]; exact wrote175
  · rw [away184 _ (by unfold Far; decide)]; rw [away182 _ (by unfold Far; decide)]; rw [away180 _ (by unfold Far; decide)]; rw [away178 _ (by unfold Far; decide)]; exact wrote176
  · rw [away184 _ (by unfold Far; decide)]; rw [away182 _ (by unfold Far; decide)]; rw [away180 _ (by unfold Far; decide)]; exact wrote178
  · rw [away184 _ (by unfold Far; decide)]; rw [away182 _ (by unfold Far; decide)]; exact wrote180
  · rw [away184 _ (by unfold Far; decide)]; exact wrote182
  · exact wrote184
end FarmAudit.Parser
