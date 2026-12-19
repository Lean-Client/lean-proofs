import FarmAudit.HandlerInterface
namespace FarmAudit.Parser
open LeanSVM Spec Spec.Built FarmSafety
theorem pack_claim (abi : PackInputs s e r) (agree : InputAgrees s e) :
    ∃ m, Run 16 ⟨r,131,[],e⟩ m ∧ HandlerABI .claim s m := by
  have path := Run.zero (Mach.mk r 131 [] e)
  let r131 := set r 1 (r 10)
  have p131 : Run _ _ ⟨r131,132,[],e⟩ := path.snoc (movReg 131 1 10 _ _ _ lean_farms_131)
  have addr132 : r131 1 + 0xffffffffffffffd8 = 0x200000fd8 := by change r 10 + _ = _; rw [abi.sp]; decide
  let r132 := set r131 1 0x200000fd8
  have p132 : Run _ _ ⟨r132,133,[],e⟩ := p131.snoc (addImm 132 1 _ _ r131 [] e lean_farms_132 addr132)
  have sp133 : r132 10 = 0x200001000 := abi.sp
  have addr133 : r132 10 + 0xffffffffffffffd8 = 0x200000fd8 := by rw [sp133]; decide
  obtain ⟨e133,step133,agree133,wrote133,away133⟩ := spillFrame 133 10 8 r132 [] _ _ (entry s 4) e lean_farms_133 addr133 (abi.vault) agree (by decide)
  have p133 : Run _ _ ⟨r132,134,[],e133⟩ := p132.snoc (step133)
  have sp134 : r132 10 = 0x200001000 := abi.sp
  have addr134 : r132 10 + 0xffffffffffffffe0 = 0x200000fe0 := by rw [sp134]; decide
  obtain ⟨e134,step134,agree134,wrote134,away134⟩ := spillFrame 134 10 6 r132 [] _ _ (entry s 5) e133 lean_farms_134 addr134 (abi.mint) agree133 (by decide)
  have p134 : Run _ _ ⟨r132,135,[],e134⟩ := p133.snoc (step134)
  have sp135 : r132 10 = 0x200001000 := abi.sp
  have addr135 : r132 10 + 0xffffffffffffffa8 = 0x200000fa8 := by rw [sp135]; decide
  have val135 : e134.readU64 0x200000fa8 = (entry s 6) := by rw [away134 _ (by unfold Far; decide)]; rw [away133 _ (by unfold Far; decide)]; exact abi.auth
  let r135 := set r132 0 (entry s 6)
  have p135 : Run _ _ ⟨r135,136,[],e134⟩ := p134.snoc (loadWord 135 0 10 _ _ _ r132 [] e134 lean_farms_135 addr135 val135)
  have sp136 : r135 10 = 0x200001000 := abi.sp
  have addr136 : r135 10 + 0xffffffffffffffe8 = 0x200000fe8 := by rw [sp136]; decide
  obtain ⟨e136,step136,agree136,wrote136,away136⟩ := spillFrame 136 10 0 r135 [] _ _ (entry s 6) e134 lean_farms_136 addr136 (rfl) agree134 (by decide)
  have p136 : Run _ _ ⟨r135,137,[],e136⟩ := p135.snoc (step136)
  have sp137 : r135 10 = 0x200001000 := abi.sp
  have addr137 : r135 10 + 0xffffffffffffff90 = 0x200000f90 := by rw [sp137]; decide
  have val137 : e136.readU64 0x200000f90 = (entry s 7) := by rw [away136 _ (by unfold Far; decide)]; rw [away134 _ (by unfold Far; decide)]; rw [away133 _ (by unfold Far; decide)]; exact abi.token
  let r137 := set r135 0 (entry s 7)
  have p137 : Run _ _ ⟨r137,138,[],e136⟩ := p136.snoc (loadWord 137 0 10 _ _ _ r135 [] e136 lean_farms_137 addr137 val137)
  have sp138 : r137 10 = 0x200001000 := abi.sp
  have addr138 : r137 10 + 0xfffffffffffffff0 = 0x200000ff0 := by rw [sp138]; decide
  obtain ⟨e138,step138,agree138,wrote138,away138⟩ := spillFrame 138 10 0 r137 [] _ _ (entry s 7) e136 lean_farms_138 addr138 (rfl) agree136 (by decide)
  have p138 : Run _ _ ⟨r137,139,[],e138⟩ := p137.snoc (step138)
  have sp139 : r137 10 = 0x200001000 := abi.sp
  have addr139 : r137 10 + 0xffffffffffffffc0 = 0x200000fc0 := by rw [sp139]; decide
  have val139 : e138.readU64 0x200000fc0 = (dataPtr s + dataLen s) := by rw [away138 _ (by unfold Far; decide)]; rw [away136 _ (by unfold Far; decide)]; rw [away134 _ (by unfold Far; decide)]; rw [away133 _ (by unfold Far; decide)]; exact abi.pid
  let r139 := set r137 0 (dataPtr s + dataLen s)
  have p139 : Run _ _ ⟨r139,140,[],e138⟩ := p138.snoc (loadWord 139 0 10 _ _ _ r137 [] e138 lean_farms_139 addr139 val139)
  have sp140 : r139 10 = 0x200001000 := abi.sp
  have addr140 : r139 10 + 0xfffffffffffffff8 = 0x200000ff8 := by rw [sp140]; decide
  obtain ⟨e140,step140,agree140,wrote140,away140⟩ := spillFrame 140 10 0 r139 [] _ _ (dataPtr s + dataLen s) e138 lean_farms_140 addr140 (rfl) agree138 (by decide)
  have p140 : Run _ _ ⟨r139,141,[],e140⟩ := p139.snoc (step140)
  have sp141 : r139 10 = 0x200001000 := abi.sp
  have addr141 : r139 10 + 0xffffffffffffff98 = 0x200000f98 := by rw [sp141]; decide
  have val141 : e140.readU64 0x200000f98 = (entry s 1) := by rw [away140 _ (by unfold Far; decide)]; rw [away138 _ (by unfold Far; decide)]; rw [away136 _ (by unfold Far; decide)]; rw [away134 _ (by unfold Far; decide)]; rw [away133 _ (by unfold Far; decide)]; exact abi.pos
  let r141 := set r139 2 (entry s 1)
  have p141 : Run _ _ ⟨r141,142,[],e140⟩ := p140.snoc (loadWord 141 2 10 _ _ _ r139 [] e140 lean_farms_141 addr141 val141)
  have sp142 : r141 10 = 0x200001000 := abi.sp
  have addr142 : r141 10 + 0xffffffffffffffa0 = 0x200000fa0 := by rw [sp142]; decide
  have val142 : e140.readU64 0x200000fa0 = (entry s 2) := by rw [away140 _ (by unfold Far; decide)]; rw [away138 _ (by unfold Far; decide)]; rw [away136 _ (by unfold Far; decide)]; rw [away134 _ (by unfold Far; decide)]; rw [away133 _ (by unfold Far; decide)]; exact abi.owner
  let r142 := set r141 3 (entry s 2)
  have p142 : Run _ _ ⟨r142,143,[],e140⟩ := p141.snoc (loadWord 142 3 10 _ _ _ r141 [] e140 lean_farms_142 addr142 val142)
  have sp143 : r142 10 = 0x200001000 := abi.sp
  have addr143 : r142 10 + 0xffffffffffffffb0 = 0x200000fb0 := by rw [sp143]; decide
  have val143 : e140.readU64 0x200000fb0 = (entry s 3) := by rw [away140 _ (by unfold Far; decide)]; rw [away138 _ (by unfold Far; decide)]; rw [away136 _ (by unfold Far; decide)]; rw [away134 _ (by unfold Far; decide)]; rw [away133 _ (by unfold Far; decide)]; exact abi.dest
  let r143 := set r142 4 (entry s 3)
  have p143 : Run _ _ ⟨r143,144,[],e140⟩ := p142.snoc (loadWord 143 4 10 _ _ _ r142 [] e140 lean_farms_143 addr143 val143)
  let r144 := set r143 5 (r143 1)
  have p144 : Run _ _ ⟨r144,145,[],e140⟩ := p143.snoc (movReg 144 5 1 _ _ _ lean_farms_144)
  have sp145 : r144 10 = 0x200001000 := abi.sp
  have addr145 : r144 10 + 0xffffffffffffffb8 = 0x200000fb8 := by rw [sp145]; decide
  have val145 : e140.readU64 0x200000fb8 = (entry s 0) := by rw [away140 _ (by unfold Far; decide)]; rw [away138 _ (by unfold Far; decide)]; rw [away136 _ (by unfold Far; decide)]; rw [away134 _ (by unfold Far; decide)]; rw [away133 _ (by unfold Far; decide)]; exact abi.farm
  let r145 := set r144 1 (entry s 0)
  have p145 : Run _ _ ⟨r145,146,[],e140⟩ := p144.snoc (loadWord 145 1 10 _ _ _ r144 [] e140 lean_farms_145 addr145 val145)
  let callee := Mach.mk (set r145 10 (r145 10+4096)) 774 [⟨r145 6,r145 7,r145 8,r145 9,r145 10,147⟩] e140
  have last : Run _ _ callee := p145.snoc (by simp only [step,lean_farms_146]; rfl)
  have regsp : r145 10 = 0x200001000 := abi.sp
  have top : r145 10 + 4096 = 0x200002000 := by rw [regsp]; decide
  refine ⟨callee,last,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,top,?_,agree140⟩⟩
  change stackArgs _ s e140
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [away140 _ (by unfold Far; decide)]; rw [away138 _ (by unfold Far; decide)]; rw [away136 _ (by unfold Far; decide)]; rw [away134 _ (by unfold Far; decide)]; exact wrote133
  · rw [away140 _ (by unfold Far; decide)]; rw [away138 _ (by unfold Far; decide)]; rw [away136 _ (by unfold Far; decide)]; exact wrote134
  · rw [away140 _ (by unfold Far; decide)]; rw [away138 _ (by unfold Far; decide)]; exact wrote136
  · rw [away140 _ (by unfold Far; decide)]; exact wrote138
  · exact wrote140
end FarmAudit.Parser
