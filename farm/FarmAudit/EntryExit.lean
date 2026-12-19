import FarmAudit.FarmEntryPoints
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser
theorem enter_exit (abi : HandlerABI .exit s m) :
    ∃ v, Run 15 m v ∧ Before .exit s v := by
  obtain ⟨r,pc,fs,e⟩ := m
  have pcEq : pc = 502 := abi.pc
  subst pc
  obtain ⟨w0,w1,w2,w3,w4⟩ := abi.extra
  have path := Run.zero (Mach.mk r 502 fs e)
  let r502 := Spec.set r 6 (r 1)
  have p502 : Run _ _ ⟨r502,503,fs,e⟩ := path.snoc (movReg 502 6 1 _ _ _ lean_farms_502)
  let r503 := Spec.set r502 7 (r502 2)
  have p503 : Run _ _ ⟨r503,504,fs,e⟩ := p502.snoc (movReg 503 7 2 _ _ _ lean_farms_503)
  have base504 : r503 10 = 0x200002000 := abi.sp
  have addr504 : r503 10 + 0xffffffffffffff90 = 0x200001f90 := by rw [base504]; decide
  obtain ⟨e504,step504,agree504,wrote504,away504⟩ := spillFrame 504 10 3 r503 fs _ _ (entry s 2) e lean_farms_504 addr504 (abi.arg3) abi.inputs (by decide)
  have p504 : Run _ _ ⟨r503,505,fs,e504⟩ := p503.snoc (step504)
  have base505 : r503 10 = 0x200002000 := abi.sp
  have addr505 : r503 10 + 0xffffffffffffff88 = 0x200001f88 := by rw [base505]; decide
  obtain ⟨e505,step505,agree505,wrote505,away505⟩ := spillFrame 505 10 4 r503 fs _ _ (entry s 3) e504 lean_farms_505 addr505 (abi.arg4) agree504 (by decide)
  have p505 : Run _ _ ⟨r503,506,fs,e505⟩ := p504.snoc (step505)
  let r506 := Spec.set r503 1 (r503 5)
  have p506 : Run _ _ ⟨r506,507,fs,e505⟩ := p505.snoc (movReg 506 1 5 _ _ _ lean_farms_506)
  have base507 : r506 1 = 0x200000fd8 := abi.blockPtr
  have addr507 : r506 1 + 0x0 = 0x200000fd8 := by rw [base507]; decide
  have val507 : e505.readU64 0x200000fd8 = (entry s 4) := by rw [away505 _ (by unfold Far; decide)]; rw [away504 _ (by unfold Far; decide)]; exact w0
  let r507 := Spec.set r506 0 (entry s 4)
  have p507 : Run _ _ ⟨r507,508,fs,e505⟩ := p506.snoc (loadWord 507 0 1 _ _ _ r506 fs e505 lean_farms_507 addr507 val507)
  have base508 : r507 10 = 0x200002000 := abi.sp
  have addr508 : r507 10 + 0xffffffffffffff70 = 0x200001f70 := by rw [base508]; decide
  obtain ⟨e508,step508,agree508,wrote508,away508⟩ := spillFrame 508 10 0 r507 fs _ _ (entry s 4) e505 lean_farms_508 addr508 (rfl) agree505 (by decide)
  have p508 : Run _ _ ⟨r507,509,fs,e508⟩ := p507.snoc (step508)
  have base509 : r507 1 = 0x200000fd8 := abi.blockPtr
  have addr509 : r507 1 + 0x8 = 0x200000fe0 := by rw [base509]; decide
  have val509 : e508.readU64 0x200000fe0 = (entry s 5) := by rw [away508 _ (by unfold Far; decide)]; rw [away505 _ (by unfold Far; decide)]; rw [away504 _ (by unfold Far; decide)]; exact w1
  let r509 := Spec.set r507 9 (entry s 5)
  have p509 : Run _ _ ⟨r509,510,fs,e508⟩ := p508.snoc (loadWord 509 9 1 _ _ _ r507 fs e508 lean_farms_509 addr509 val509)
  have base510 : r509 1 = 0x200000fd8 := abi.blockPtr
  have addr510 : r509 1 + 0x10 = 0x200000fe8 := by rw [base510]; decide
  have val510 : e508.readU64 0x200000fe8 = (entry s 6) := by rw [away508 _ (by unfold Far; decide)]; rw [away505 _ (by unfold Far; decide)]; rw [away504 _ (by unfold Far; decide)]; exact w2
  let r510 := Spec.set r509 0 (entry s 6)
  have p510 : Run _ _ ⟨r510,511,fs,e508⟩ := p509.snoc (loadWord 510 0 1 _ _ _ r509 fs e508 lean_farms_510 addr510 val510)
  have base511 : r510 10 = 0x200002000 := abi.sp
  have addr511 : r510 10 + 0xffffffffffffff80 = 0x200001f80 := by rw [base511]; decide
  obtain ⟨e511,step511,agree511,wrote511,away511⟩ := spillFrame 511 10 0 r510 fs _ _ (entry s 6) e508 lean_farms_511 addr511 (rfl) agree508 (by decide)
  have p511 : Run _ _ ⟨r510,512,fs,e511⟩ := p510.snoc (step511)
  have base512 : r510 1 = 0x200000fd8 := abi.blockPtr
  have addr512 : r510 1 + 0x18 = 0x200000ff0 := by rw [base512]; decide
  have val512 : e511.readU64 0x200000ff0 = (entry s 7) := by rw [away511 _ (by unfold Far; decide)]; rw [away508 _ (by unfold Far; decide)]; rw [away505 _ (by unfold Far; decide)]; rw [away504 _ (by unfold Far; decide)]; exact w3
  let r512 := Spec.set r510 0 (entry s 7)
  have p512 : Run _ _ ⟨r512,513,fs,e511⟩ := p511.snoc (loadWord 512 0 1 _ _ _ r510 fs e511 lean_farms_512 addr512 val512)
  have base513 : r512 10 = 0x200002000 := abi.sp
  have addr513 : r512 10 + 0xffffffffffffff78 = 0x200001f78 := by rw [base513]; decide
  obtain ⟨e513,step513,agree513,wrote513,away513⟩ := spillFrame 513 10 0 r512 fs _ _ (entry s 7) e511 lean_farms_513 addr513 (rfl) agree511 (by decide)
  have p513 : Run _ _ ⟨r512,514,fs,e513⟩ := p512.snoc (step513)
  have base514 : r512 1 = 0x200000fd8 := abi.blockPtr
  have addr514 : r512 1 + 0x20 = 0x200000ff8 := by rw [base514]; decide
  have val514 : e513.readU64 0x200000ff8 = (dataPtr s + dataLen s) := by rw [away513 _ (by unfold Far; decide)]; rw [away511 _ (by unfold Far; decide)]; rw [away508 _ (by unfold Far; decide)]; rw [away505 _ (by unfold Far; decide)]; rw [away504 _ (by unfold Far; decide)]; exact w4
  let r514 := Spec.set r512 8 (dataPtr s + dataLen s)
  have p514 : Run _ _ ⟨r514,515,fs,e513⟩ := p513.snoc (loadWord 514 8 1 _ _ _ r512 fs e513 lean_farms_514 addr514 val514)
  let r515 := Spec.set r514 1 (r514 6)
  have p515 : Run _ _ ⟨r515,516,fs,e513⟩ := p514.snoc (movReg 515 1 6 _ _ _ lean_farms_515)
  let r516 := Spec.set r515 2 (r515 8)
  have p516 : Run _ _ ⟨r516,517,fs,e513⟩ := p515.snoc (movReg 516 2 8 _ _ _ lean_farms_516)
  refine ⟨_,p516,⟨rfl,abi.stack,(fun _ => abi.arg1),rfl,abi.sp,?_,agree513⟩⟩
  have slot504 : e513.readU64 0x200001f90 = (entry s 2) := by rw [away513 _ (by unfold Far; decide)]; rw [away511 _ (by unfold Far; decide)]; rw [away508 _ (by unfold Far; decide)]; rw [away505 _ (by unfold Far; decide)]; exact wrote504
  have slot505 : e513.readU64 0x200001f88 = (entry s 3) := by rw [away513 _ (by unfold Far; decide)]; rw [away511 _ (by unfold Far; decide)]; rw [away508 _ (by unfold Far; decide)]; exact wrote505
  have slot508 : e513.readU64 0x200001f70 = (entry s 4) := by rw [away513 _ (by unfold Far; decide)]; rw [away511 _ (by unfold Far; decide)]; exact wrote508
  have slot511 : e513.readU64 0x200001f80 = (entry s 6) := by rw [away513 _ (by unfold Far; decide)]; exact wrote511
  have slot513 : e513.readU64 0x200001f78 = (entry s 7) := by exact wrote513
  exact ⟨abi.arg1,abi.arg2,rfl,rfl,slot504,slot505,slot508,slot511,slot513⟩
end FarmAudit.Guard
