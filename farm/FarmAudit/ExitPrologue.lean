import FarmAudit.FullArguments

namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

/-- Inputs passed to checkFarm and the live values saved in Exit's frame. -/
structure CheckFarmArgs (s : SvmState) (m : Mach) : Prop where
  farm : m.reg 1 = entry s 0
  pid : m.reg 2 = dataPtr s + dataLen s
  savedFarm : m.reg 6 = entry s 0
  savedPos : m.reg 7 = entry s 1
  savedPid : m.reg 8 = dataPtr s + dataLen s
  mint : m.reg 9 = entry s 5
  owner : m.env.readU64 0x200001f90 = entry s 2
  dest : m.env.readU64 0x200001f88 = entry s 3
  vault : m.env.readU64 0x200001f70 = entry s 4
  auth : m.env.readU64 0x200001f80 = entry s 6
  token : m.env.readU64 0x200001f78 = entry s 7
  sp : m.reg 10 = 0x200003000

theorem call_check_farm (abi : HandlerArgs s ⟨r,502,fs,e⟩) (agree : InputAgrees s e)
    (frames : fs.map Frame.ret = [126]) :
    ∃ m, Run 16 ⟨r,502,fs,e⟩ m ∧ m.pc = 235 ∧ m.frames.map Frame.ret = [518,126] ∧
      CheckFarmArgs s m ∧ InputAgrees s m.env := by
  have path0 := Run.zero (Mach.mk r 502 fs e)
  let r502 := set r 6 (r 1)
  have path502 : Run _ _ ⟨r502,503,fs,e⟩ := path0.snoc (movReg 502 6 1 _ _ _ lean_farms_502)
  let r503 := set r502 7 (r502 2)
  have path503 : Run _ _ ⟨r503,504,fs,e⟩ := path502.snoc (movReg 503 7 2 _ _ _ lean_farms_503)
  have haddr504 : r503 10 + 0xffffffffffffff90 = 0x200001f90 := by
    have hbase : r503 10 = 0x200002000 := abi.sp
    rw [hbase]; decide
  obtain ⟨e504,ins504,agree504,wrote504,away504⟩ := spillFrame 504 10 3 r503 fs 0xffffffffffffff90 0x200001f90 (entry s 2) e lean_farms_504 haddr504 (abi.owner) agree (by decide)
  have path504 : Run _ _ ⟨r503,505,fs,e504⟩ := path503.snoc (ins504)
  have haddr505 : r503 10 + 0xffffffffffffff88 = 0x200001f88 := by
    have hbase : r503 10 = 0x200002000 := abi.sp
    rw [hbase]; decide
  obtain ⟨e505,ins505,agree505,wrote505,away505⟩ := spillFrame 505 10 4 r503 fs 0xffffffffffffff88 0x200001f88 (entry s 3) e504 lean_farms_505 haddr505 (abi.dest) agree504 (by decide)
  have path505 : Run _ _ ⟨r503,506,fs,e505⟩ := path504.snoc (ins505)
  let r506 := set r503 1 (r503 5)
  have path506 : Run _ _ ⟨r506,507,fs,e505⟩ := path505.snoc (movReg 506 1 5 _ _ _ lean_farms_506)
  have read507 : e505.readU64 0x200000fd8 = (entry s 4) := by
    rw [away505 _ (by unfold Far; decide)]
    rw [away504 _ (by unfold Far; decide)]
    exact abi.vault
  have haddr507 : r506 1 + 0x0 = 0x200000fd8 := by
    have hbase : r506 1 = 0x200000fd8 := abi.blockPtr
    rw [hbase]; decide
  let r507 := set r506 0 (entry s 4)
  have path507 : Run _ _ ⟨r507,508,fs,e505⟩ := path506.snoc (loadWord 507 0 1 0x0 0x200000fd8 _ _ _ _ lean_farms_507 haddr507 read507)
  have haddr508 : r507 10 + 0xffffffffffffff70 = 0x200001f70 := by
    have hbase : r507 10 = 0x200002000 := abi.sp
    rw [hbase]; decide
  obtain ⟨e508,ins508,agree508,wrote508,away508⟩ := spillFrame 508 10 0 r507 fs 0xffffffffffffff70 0x200001f70 (entry s 4) e505 lean_farms_508 haddr508 (rfl) agree505 (by decide)
  have path508 : Run _ _ ⟨r507,509,fs,e508⟩ := path507.snoc (ins508)
  have read509 : e508.readU64 0x200000fe0 = (entry s 5) := by
    rw [away508 _ (by unfold Far; decide)]
    rw [away505 _ (by unfold Far; decide)]
    rw [away504 _ (by unfold Far; decide)]
    exact abi.mint
  have haddr509 : r507 1 + 0x8 = 0x200000fe0 := by
    have hbase : r507 1 = 0x200000fd8 := abi.blockPtr
    rw [hbase]; decide
  let r509 := set r507 9 (entry s 5)
  have path509 : Run _ _ ⟨r509,510,fs,e508⟩ := path508.snoc (loadWord 509 9 1 0x8 0x200000fe0 _ _ _ _ lean_farms_509 haddr509 read509)
  have read510 : e508.readU64 0x200000fe8 = (entry s 6) := by
    rw [away508 _ (by unfold Far; decide)]
    rw [away505 _ (by unfold Far; decide)]
    rw [away504 _ (by unfold Far; decide)]
    exact abi.auth
  have haddr510 : r509 1 + 0x10 = 0x200000fe8 := by
    have hbase : r509 1 = 0x200000fd8 := abi.blockPtr
    rw [hbase]; decide
  let r510 := set r509 0 (entry s 6)
  have path510 : Run _ _ ⟨r510,511,fs,e508⟩ := path509.snoc (loadWord 510 0 1 0x10 0x200000fe8 _ _ _ _ lean_farms_510 haddr510 read510)
  have haddr511 : r510 10 + 0xffffffffffffff80 = 0x200001f80 := by
    have hbase : r510 10 = 0x200002000 := abi.sp
    rw [hbase]; decide
  obtain ⟨e511,ins511,agree511,wrote511,away511⟩ := spillFrame 511 10 0 r510 fs 0xffffffffffffff80 0x200001f80 (entry s 6) e508 lean_farms_511 haddr511 (rfl) agree508 (by decide)
  have path511 : Run _ _ ⟨r510,512,fs,e511⟩ := path510.snoc (ins511)
  have read512 : e511.readU64 0x200000ff0 = (entry s 7) := by
    rw [away511 _ (by unfold Far; decide)]
    rw [away508 _ (by unfold Far; decide)]
    rw [away505 _ (by unfold Far; decide)]
    rw [away504 _ (by unfold Far; decide)]
    exact abi.token
  have haddr512 : r510 1 + 0x18 = 0x200000ff0 := by
    have hbase : r510 1 = 0x200000fd8 := abi.blockPtr
    rw [hbase]; decide
  let r512 := set r510 0 (entry s 7)
  have path512 : Run _ _ ⟨r512,513,fs,e511⟩ := path511.snoc (loadWord 512 0 1 0x18 0x200000ff0 _ _ _ _ lean_farms_512 haddr512 read512)
  have haddr513 : r512 10 + 0xffffffffffffff78 = 0x200001f78 := by
    have hbase : r512 10 = 0x200002000 := abi.sp
    rw [hbase]; decide
  obtain ⟨e513,ins513,agree513,wrote513,away513⟩ := spillFrame 513 10 0 r512 fs 0xffffffffffffff78 0x200001f78 (entry s 7) e511 lean_farms_513 haddr513 (rfl) agree511 (by decide)
  have path513 : Run _ _ ⟨r512,514,fs,e513⟩ := path512.snoc (ins513)
  have read514 : e513.readU64 0x200000ff8 = (dataPtr s + dataLen s) := by
    rw [away513 _ (by unfold Far; decide)]
    rw [away511 _ (by unfold Far; decide)]
    rw [away508 _ (by unfold Far; decide)]
    rw [away505 _ (by unfold Far; decide)]
    rw [away504 _ (by unfold Far; decide)]
    exact abi.pid
  have haddr514 : r512 1 + 0x20 = 0x200000ff8 := by
    have hbase : r512 1 = 0x200000fd8 := abi.blockPtr
    rw [hbase]; decide
  let r514 := set r512 8 (dataPtr s + dataLen s)
  have path514 : Run _ _ ⟨r514,515,fs,e513⟩ := path513.snoc (loadWord 514 8 1 0x20 0x200000ff8 _ _ _ _ lean_farms_514 haddr514 read514)
  let r515 := set r514 1 (r514 6)
  have path515 : Run _ _ ⟨r515,516,fs,e513⟩ := path514.snoc (movReg 515 1 6 _ _ _ lean_farms_515)
  let r516 := set r515 2 (r515 8)
  have path516 : Run _ _ ⟨r516,517,fs,e513⟩ := path515.snoc (movReg 516 2 8 _ _ _ lean_farms_516)
  have saved2 : e513.readU64 0x200001f90 = (entry s 2) := by
    rw [away513 _ (by unfold Far; decide)]
    rw [away511 _ (by unfold Far; decide)]
    rw [away508 _ (by unfold Far; decide)]
    rw [away505 _ (by unfold Far; decide)]
    exact wrote504
  have saved3 : e513.readU64 0x200001f88 = (entry s 3) := by
    rw [away513 _ (by unfold Far; decide)]
    rw [away511 _ (by unfold Far; decide)]
    rw [away508 _ (by unfold Far; decide)]
    exact wrote505
  have saved4 : e513.readU64 0x200001f70 = (entry s 4) := by
    rw [away513 _ (by unfold Far; decide)]
    rw [away511 _ (by unfold Far; decide)]
    exact wrote508
  have saved6 : e513.readU64 0x200001f80 = (entry s 6) := by
    rw [away513 _ (by unfold Far; decide)]
    exact wrote511
  have saved7 : e513.readU64 0x200001f78 = (entry s 7) := by
    exact wrote513
  have depth := congrArg List.length frames
  have room : ¬64 ≤ fs.length + 1 := by simp at depth; omega
  let frame : Frame := ⟨r516 6,r516 7,r516 8,r516 9,r516 10,518⟩
  let rr := set r516 10 (r516 10 + 4096)
  have sp' : r516 10 + 4096 = 0x200003000 := by
    have h : r516 10 = 0x200002000 := abi.sp
    rw [h]; decide
  have call : Run 16 _ ⟨rr,235,frame::fs,e513⟩ := path516.snoc (by simp only [step,lean_farms_517,room,ite_false]; rfl)
  refine ⟨_,call,rfl,?_,⟨abi.farm,rfl,abi.farm,abi.pos,rfl,rfl,saved2,saved3,saved4,saved6,saved7,sp'⟩,agree513⟩
  exact congrArg (518 :: ·) frames

theorem start_to_check_farm {s : SvmState} {pid p d : Key} {c : Chain}
    (machine : Machine s pid) (call : ExitCall LeanFarms.adapter pid c s p d) :
    ∃ n m, Run n (start lean_farms s) m ∧ m.pc = 235 ∧ m.frames.map Frame.ret = [518,126] ∧
      CheckFarmArgs s m ∧ InputAgrees s m.env := by
  obtain ⟨_,⟨r,pc,fs,e⟩,path,atHandler,frames,abi,agree⟩ := start_with_arguments call machine.laid
  change pc = 502 at atHandler
  subst pc
  obtain ⟨m,body,atCheck,returns,args,h⟩ := call_check_farm abi agree frames
  exact ⟨_,m,run_append path body,atCheck,returns,args,h⟩

end FarmAudit
