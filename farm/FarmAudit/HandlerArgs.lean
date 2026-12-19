import FarmAudit.AbiStep

namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

/-- r5 points into the caller's frame; the last word locates the serialized program id. -/
structure HandlerArgs (s : SvmState) (m : Mach) : Prop where
  farm : m.reg 1 = entry s LeanFarms.adapter.xFarm
  pos : m.reg 2 = entry s LeanFarms.adapter.xPos
  owner : m.reg 3 = entry s LeanFarms.adapter.xOwner
  dest : m.reg 4 = entry s LeanFarms.adapter.xDest
  blockPtr : m.reg 5 = 0x200000fd8
  vault : m.env.readU64 0x200000fd8 = entry s LeanFarms.adapter.xVault
  mint : m.env.readU64 0x200000fe0 = entry s LeanFarms.adapter.xMint
  auth : m.env.readU64 0x200000fe8 = entry s LeanFarms.adapter.xAuth
  token : m.env.readU64 0x200000ff0 = entry s LeanFarms.adapter.xToken
  pid : m.env.readU64 0x200000ff8 = dataPtr s + dataLen s
  sp : m.reg 10 = 0x200002000

structure AtCall (s e : SvmState) (r : Nat → UInt64) : Prop where
  farm : r 1 = entry s 0
  pos : r 2 = entry s 1
  owner : r 3 = entry s 2
  dest : r 4 = entry s 3
  blockPtr : r 5 = 0x200000fd8
  vault : e.readU64 0x200000fd8 = entry s 4
  mint : e.readU64 0x200000fe0 = entry s 5
  auth : e.readU64 0x200000fe8 = entry s 6
  token : e.readU64 0x200000ff0 = entry s 7
  pid : e.readU64 0x200000ff8 = dataPtr s + dataLen s
  sp : r 10 = 0x200001000

private theorem finish_pack (a : AtCall s e r) (h : InputAgrees s e) :
    ∃ m, Run 1 ⟨r,125,[],e⟩ m ∧ m.pc = 502 ∧ m.frames.map Frame.ret = [126] ∧
      HandlerArgs s m ∧ InputAgrees s m.env := by
  have sp' : r 10 + 4096 = 0x200002000 := by rw [a.sp]; decide
  exact ⟨_,(Run.zero _).snoc (exit_call r [] e (by decide)),rfl,rfl,
    ⟨a.farm,a.pos,a.owner,a.dest,a.blockPtr,a.vault,a.mint,a.auth,a.token,a.pid,sp'⟩,h⟩

private theorem pack_words (abi : PackInputs s e r) (agree : InputAgrees s e) :
    ∃ u t, Run 15 ⟨r,110,[],e⟩ ⟨u,125,[],t⟩ ∧ AtCall s t u ∧ InputAgrees s t := by
  have path0 := Run.zero (Mach.mk r 110 [] e)
  let r110 := set r 1 (r 10)
  have path110 : Run _ _ ⟨r110,111,[],e⟩ := path0.snoc (movReg 110 1 10 _ _ _ lean_farms_110)
  have packAddr : r110 1 + 0xffffffffffffffd8 = 0x200000fd8 := by
    change r 10 + _ = _; rw [abi.sp]; decide
  let r111 := set r110 1 0x200000fd8
  have path111 : Run _ _ ⟨r111,112,[],e⟩ := path110.snoc (addImm 111 1 _ _ r110 [] e lean_farms_111 packAddr)
  have haddr112 : r111 10 + 0xffffffffffffffd8 = 0x200000fd8 := by
    have hbase : r111 10 = 0x200001000 := abi.sp
    rw [hbase]; decide
  obtain ⟨e112,ins112,agree112,wrote112,away112⟩ := spillFrame 112 10 8 r111 [] 0xffffffffffffffd8 0x200000fd8 (entry s 4) e lean_farms_112 haddr112 (abi.vault) agree (by decide)
  have path112 : Run _ _ ⟨r111,113,[],e112⟩ := path111.snoc (ins112)
  have haddr113 : r111 10 + 0xffffffffffffffe0 = 0x200000fe0 := by
    have hbase : r111 10 = 0x200001000 := abi.sp
    rw [hbase]; decide
  obtain ⟨e113,ins113,agree113,wrote113,away113⟩ := spillFrame 113 10 6 r111 [] 0xffffffffffffffe0 0x200000fe0 (entry s 5) e112 lean_farms_113 haddr113 (abi.mint) agree112 (by decide)
  have path113 : Run _ _ ⟨r111,114,[],e113⟩ := path112.snoc (ins113)
  have read114 : e113.readU64 0x200000fa8 = (entry s 6) := by
    rw [away113 _ (by unfold Far; decide)]
    rw [away112 _ (by unfold Far; decide)]
    exact abi.auth
  have haddr114 : r111 10 + 0xffffffffffffffa8 = 0x200000fa8 := by
    have hbase : r111 10 = 0x200001000 := abi.sp
    rw [hbase]; decide
  let r114 := set r111 0 (entry s 6)
  have path114 : Run _ _ ⟨r114,115,[],e113⟩ := path113.snoc (loadWord 114 0 10 0xffffffffffffffa8 0x200000fa8 _ _ _ _ lean_farms_114 haddr114 read114)
  have haddr115 : r114 10 + 0xffffffffffffffe8 = 0x200000fe8 := by
    have hbase : r114 10 = 0x200001000 := abi.sp
    rw [hbase]; decide
  obtain ⟨e115,ins115,agree115,wrote115,away115⟩ := spillFrame 115 10 0 r114 [] 0xffffffffffffffe8 0x200000fe8 (entry s 6) e113 lean_farms_115 haddr115 (rfl) agree113 (by decide)
  have path115 : Run _ _ ⟨r114,116,[],e115⟩ := path114.snoc (ins115)
  have read116 : e115.readU64 0x200000f90 = (entry s 7) := by
    rw [away115 _ (by unfold Far; decide)]
    rw [away113 _ (by unfold Far; decide)]
    rw [away112 _ (by unfold Far; decide)]
    exact abi.token
  have haddr116 : r114 10 + 0xffffffffffffff90 = 0x200000f90 := by
    have hbase : r114 10 = 0x200001000 := abi.sp
    rw [hbase]; decide
  let r116 := set r114 0 (entry s 7)
  have path116 : Run _ _ ⟨r116,117,[],e115⟩ := path115.snoc (loadWord 116 0 10 0xffffffffffffff90 0x200000f90 _ _ _ _ lean_farms_116 haddr116 read116)
  have haddr117 : r116 10 + 0xfffffffffffffff0 = 0x200000ff0 := by
    have hbase : r116 10 = 0x200001000 := abi.sp
    rw [hbase]; decide
  obtain ⟨e117,ins117,agree117,wrote117,away117⟩ := spillFrame 117 10 0 r116 [] 0xfffffffffffffff0 0x200000ff0 (entry s 7) e115 lean_farms_117 haddr117 (rfl) agree115 (by decide)
  have path117 : Run _ _ ⟨r116,118,[],e117⟩ := path116.snoc (ins117)
  have read118 : e117.readU64 0x200000fc0 = (dataPtr s + dataLen s) := by
    rw [away117 _ (by unfold Far; decide)]
    rw [away115 _ (by unfold Far; decide)]
    rw [away113 _ (by unfold Far; decide)]
    rw [away112 _ (by unfold Far; decide)]
    exact abi.pid
  have haddr118 : r116 10 + 0xffffffffffffffc0 = 0x200000fc0 := by
    have hbase : r116 10 = 0x200001000 := abi.sp
    rw [hbase]; decide
  let r118 := set r116 0 (dataPtr s + dataLen s)
  have path118 : Run _ _ ⟨r118,119,[],e117⟩ := path117.snoc (loadWord 118 0 10 0xffffffffffffffc0 0x200000fc0 _ _ _ _ lean_farms_118 haddr118 read118)
  have haddr119 : r118 10 + 0xfffffffffffffff8 = 0x200000ff8 := by
    have hbase : r118 10 = 0x200001000 := abi.sp
    rw [hbase]; decide
  obtain ⟨e119,ins119,agree119,wrote119,away119⟩ := spillFrame 119 10 0 r118 [] 0xfffffffffffffff8 0x200000ff8 (dataPtr s + dataLen s) e117 lean_farms_119 haddr119 (rfl) agree117 (by decide)
  have path119 : Run _ _ ⟨r118,120,[],e119⟩ := path118.snoc (ins119)
  have read120 : e119.readU64 0x200000f98 = (entry s 1) := by
    rw [away119 _ (by unfold Far; decide)]
    rw [away117 _ (by unfold Far; decide)]
    rw [away115 _ (by unfold Far; decide)]
    rw [away113 _ (by unfold Far; decide)]
    rw [away112 _ (by unfold Far; decide)]
    exact abi.pos
  have haddr120 : r118 10 + 0xffffffffffffff98 = 0x200000f98 := by
    have hbase : r118 10 = 0x200001000 := abi.sp
    rw [hbase]; decide
  let r120 := set r118 2 (entry s 1)
  have path120 : Run _ _ ⟨r120,121,[],e119⟩ := path119.snoc (loadWord 120 2 10 0xffffffffffffff98 0x200000f98 _ _ _ _ lean_farms_120 haddr120 read120)
  have read121 : e119.readU64 0x200000fa0 = (entry s 2) := by
    rw [away119 _ (by unfold Far; decide)]
    rw [away117 _ (by unfold Far; decide)]
    rw [away115 _ (by unfold Far; decide)]
    rw [away113 _ (by unfold Far; decide)]
    rw [away112 _ (by unfold Far; decide)]
    exact abi.owner
  have haddr121 : r120 10 + 0xffffffffffffffa0 = 0x200000fa0 := by
    have hbase : r120 10 = 0x200001000 := abi.sp
    rw [hbase]; decide
  let r121 := set r120 3 (entry s 2)
  have path121 : Run _ _ ⟨r121,122,[],e119⟩ := path120.snoc (loadWord 121 3 10 0xffffffffffffffa0 0x200000fa0 _ _ _ _ lean_farms_121 haddr121 read121)
  have read122 : e119.readU64 0x200000fb0 = (entry s 3) := by
    rw [away119 _ (by unfold Far; decide)]
    rw [away117 _ (by unfold Far; decide)]
    rw [away115 _ (by unfold Far; decide)]
    rw [away113 _ (by unfold Far; decide)]
    rw [away112 _ (by unfold Far; decide)]
    exact abi.dest
  have haddr122 : r121 10 + 0xffffffffffffffb0 = 0x200000fb0 := by
    have hbase : r121 10 = 0x200001000 := abi.sp
    rw [hbase]; decide
  let r122 := set r121 4 (entry s 3)
  have path122 : Run _ _ ⟨r122,123,[],e119⟩ := path121.snoc (loadWord 122 4 10 0xffffffffffffffb0 0x200000fb0 _ _ _ _ lean_farms_122 haddr122 read122)
  let r123 := set r122 5 (r122 1)
  have path123 : Run _ _ ⟨r123,124,[],e119⟩ := path122.snoc (movReg 123 5 1 _ _ _ lean_farms_123)
  have read124 : e119.readU64 0x200000fb8 = (entry s 0) := by
    rw [away119 _ (by unfold Far; decide)]
    rw [away117 _ (by unfold Far; decide)]
    rw [away115 _ (by unfold Far; decide)]
    rw [away113 _ (by unfold Far; decide)]
    rw [away112 _ (by unfold Far; decide)]
    exact abi.farm
  have haddr124 : r123 10 + 0xffffffffffffffb8 = 0x200000fb8 := by
    have hbase : r123 10 = 0x200001000 := abi.sp
    rw [hbase]; decide
  let r124 := set r123 1 (entry s 0)
  have path124 : Run _ _ ⟨r124,125,[],e119⟩ := path123.snoc (loadWord 124 1 10 0xffffffffffffffb8 0x200000fb8 _ _ _ _ lean_farms_124 haddr124 read124)
  have block4 : e119.readU64 0x200000fd8 = (entry s 4) := by
    rw [away119 _ (by unfold Far; decide)]
    rw [away117 _ (by unfold Far; decide)]
    rw [away115 _ (by unfold Far; decide)]
    rw [away113 _ (by unfold Far; decide)]
    exact wrote112
  have block5 : e119.readU64 0x200000fe0 = (entry s 5) := by
    rw [away119 _ (by unfold Far; decide)]
    rw [away117 _ (by unfold Far; decide)]
    rw [away115 _ (by unfold Far; decide)]
    exact wrote113
  have block6 : e119.readU64 0x200000fe8 = (entry s 6) := by
    rw [away119 _ (by unfold Far; decide)]
    rw [away117 _ (by unfold Far; decide)]
    exact wrote115
  have block7 : e119.readU64 0x200000ff0 = (entry s 7) := by
    rw [away119 _ (by unfold Far; decide)]
    exact wrote117
  have block8 : e119.readU64 0x200000ff8 = (dataPtr s + dataLen s) := by
    exact wrote119
  have ptr : r124 5 = 0x200000fd8 := rfl
  exact ⟨r124,e119,path124,
    ⟨rfl,rfl,rfl,rfl,ptr,block4,block5,block6,block7,block8,abi.sp⟩,agree119⟩

theorem pack_handler (abi : PackInputs s e r) (agree : InputAgrees s e) :
    ∃ m, Run 16 ⟨r,110,[],e⟩ m ∧ m.pc = 502 ∧ m.frames.map Frame.ret = [126] ∧
      HandlerArgs s m ∧ InputAgrees s m.env := by
  obtain ⟨u,t,path,args,h⟩ := pack_words abi agree
  obtain ⟨m,last,pc,ret,wire,pres⟩ := finish_pack args h
  exact ⟨m,run_append path last,pc,ret,wire,pres⟩

end FarmAudit
