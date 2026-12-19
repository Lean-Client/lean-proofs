import FarmAudit.FarmEntryPoints
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser
theorem enter_claim (abi : HandlerABI .claim s m) :
    ∃ v, Run 17 m v ∧ Before .claim s v := by
  obtain ⟨r,pc,fs,e⟩ := m
  have pcEq : pc = 774 := abi.pc
  subst pc
  obtain ⟨w0,w1,w2,w3,w4⟩ := abi.extra
  have path := Run.zero (Mach.mk r 774 fs e)
  let r774 := Spec.set r 6 (r 1)
  have p774 : Run _ _ ⟨r774,775,fs,e⟩ := path.snoc (movReg 774 6 1 _ _ _ lean_farms_774)
  let r775 := Spec.set r774 7 (r774 2)
  have p775 : Run _ _ ⟨r775,776,fs,e⟩ := p774.snoc (movReg 775 7 2 _ _ _ lean_farms_775)
  have base776 : r775 10 = 0x200002000 := abi.sp
  have addr776 : r775 10 + 0xfffffffffffffef0 = 0x200001ef0 := by rw [base776]; decide
  obtain ⟨e776,step776,agree776,wrote776,away776⟩ := spillFrame 776 10 3 r775 fs _ _ (entry s 2) e lean_farms_776 addr776 (abi.arg3) abi.inputs (by decide)
  have p776 : Run _ _ ⟨r775,777,fs,e776⟩ := p775.snoc (step776)
  have base777 : r775 10 = 0x200002000 := abi.sp
  have addr777 : r775 10 + 0xfffffffffffffee8 = 0x200001ee8 := by rw [base777]; decide
  obtain ⟨e777,step777,agree777,wrote777,away777⟩ := spillFrame 777 10 4 r775 fs _ _ (entry s 3) e776 lean_farms_777 addr777 (abi.arg4) agree776 (by decide)
  have p777 : Run _ _ ⟨r775,778,fs,e777⟩ := p776.snoc (step777)
  let r778 := Spec.set r775 1 (r775 5)
  have p778 : Run _ _ ⟨r778,779,fs,e777⟩ := p777.snoc (movReg 778 1 5 _ _ _ lean_farms_778)
  have base779 : r778 1 = 0x200000fd8 := abi.blockPtr
  have addr779 : r778 1 + 0x0 = 0x200000fd8 := by rw [base779]; decide
  have val779 : e777.readU64 0x200000fd8 = (entry s 4) := by rw [away777 _ (by unfold Far; decide)]; rw [away776 _ (by unfold Far; decide)]; exact w0
  let r779 := Spec.set r778 0 (entry s 4)
  have p779 : Run _ _ ⟨r779,780,fs,e777⟩ := p778.snoc (loadWord 779 0 1 _ _ _ r778 fs e777 lean_farms_779 addr779 val779)
  have base780 : r779 10 = 0x200002000 := abi.sp
  have addr780 : r779 10 + 0xfffffffffffffec8 = 0x200001ec8 := by rw [base780]; decide
  obtain ⟨e780,step780,agree780,wrote780,away780⟩ := spillFrame 780 10 0 r779 fs _ _ (entry s 4) e777 lean_farms_780 addr780 (rfl) agree777 (by decide)
  have p780 : Run _ _ ⟨r779,781,fs,e780⟩ := p779.snoc (step780)
  have base781 : r779 1 = 0x200000fd8 := abi.blockPtr
  have addr781 : r779 1 + 0x8 = 0x200000fe0 := by rw [base781]; decide
  have val781 : e780.readU64 0x200000fe0 = (entry s 5) := by rw [away780 _ (by unfold Far; decide)]; rw [away777 _ (by unfold Far; decide)]; rw [away776 _ (by unfold Far; decide)]; exact w1
  let r781 := Spec.set r779 0 (entry s 5)
  have p781 : Run _ _ ⟨r781,782,fs,e780⟩ := p780.snoc (loadWord 781 0 1 _ _ _ r779 fs e780 lean_farms_781 addr781 val781)
  have base782 : r781 10 = 0x200002000 := abi.sp
  have addr782 : r781 10 + 0xfffffffffffffeb8 = 0x200001eb8 := by rw [base782]; decide
  obtain ⟨e782,step782,agree782,wrote782,away782⟩ := spillFrame 782 10 0 r781 fs _ _ (entry s 5) e780 lean_farms_782 addr782 (rfl) agree780 (by decide)
  have p782 : Run _ _ ⟨r781,783,fs,e782⟩ := p781.snoc (step782)
  have base783 : r781 1 = 0x200000fd8 := abi.blockPtr
  have addr783 : r781 1 + 0x10 = 0x200000fe8 := by rw [base783]; decide
  have val783 : e782.readU64 0x200000fe8 = (entry s 6) := by rw [away782 _ (by unfold Far; decide)]; rw [away780 _ (by unfold Far; decide)]; rw [away777 _ (by unfold Far; decide)]; rw [away776 _ (by unfold Far; decide)]; exact w2
  let r783 := Spec.set r781 0 (entry s 6)
  have p783 : Run _ _ ⟨r783,784,fs,e782⟩ := p782.snoc (loadWord 783 0 1 _ _ _ r781 fs e782 lean_farms_783 addr783 val783)
  have base784 : r783 10 = 0x200002000 := abi.sp
  have addr784 : r783 10 + 0xfffffffffffffee0 = 0x200001ee0 := by rw [base784]; decide
  obtain ⟨e784,step784,agree784,wrote784,away784⟩ := spillFrame 784 10 0 r783 fs _ _ (entry s 6) e782 lean_farms_784 addr784 (rfl) agree782 (by decide)
  have p784 : Run _ _ ⟨r783,785,fs,e784⟩ := p783.snoc (step784)
  have base785 : r783 1 = 0x200000fd8 := abi.blockPtr
  have addr785 : r783 1 + 0x18 = 0x200000ff0 := by rw [base785]; decide
  have val785 : e784.readU64 0x200000ff0 = (entry s 7) := by rw [away784 _ (by unfold Far; decide)]; rw [away782 _ (by unfold Far; decide)]; rw [away780 _ (by unfold Far; decide)]; rw [away777 _ (by unfold Far; decide)]; rw [away776 _ (by unfold Far; decide)]; exact w3
  let r785 := Spec.set r783 0 (entry s 7)
  have p785 : Run _ _ ⟨r785,786,fs,e784⟩ := p784.snoc (loadWord 785 0 1 _ _ _ r783 fs e784 lean_farms_785 addr785 val785)
  have base786 : r785 10 = 0x200002000 := abi.sp
  have addr786 : r785 10 + 0xfffffffffffffed8 = 0x200001ed8 := by rw [base786]; decide
  obtain ⟨e786,step786,agree786,wrote786,away786⟩ := spillFrame 786 10 0 r785 fs _ _ (entry s 7) e784 lean_farms_786 addr786 (rfl) agree784 (by decide)
  have p786 : Run _ _ ⟨r785,787,fs,e786⟩ := p785.snoc (step786)
  have base787 : r785 1 = 0x200000fd8 := abi.blockPtr
  have addr787 : r785 1 + 0x20 = 0x200000ff8 := by rw [base787]; decide
  have val787 : e786.readU64 0x200000ff8 = (dataPtr s + dataLen s) := by rw [away786 _ (by unfold Far; decide)]; rw [away784 _ (by unfold Far; decide)]; rw [away782 _ (by unfold Far; decide)]; rw [away780 _ (by unfold Far; decide)]; rw [away777 _ (by unfold Far; decide)]; rw [away776 _ (by unfold Far; decide)]; exact w4
  let r787 := Spec.set r785 0 (dataPtr s + dataLen s)
  have p787 : Run _ _ ⟨r787,788,fs,e786⟩ := p786.snoc (loadWord 787 0 1 _ _ _ r785 fs e786 lean_farms_787 addr787 val787)
  have base788 : r787 10 = 0x200002000 := abi.sp
  have addr788 : r787 10 + 0xfffffffffffffed0 = 0x200001ed0 := by rw [base788]; decide
  obtain ⟨e788,step788,agree788,wrote788,away788⟩ := spillFrame 788 10 0 r787 fs _ _ (dataPtr s + dataLen s) e786 lean_farms_788 addr788 (rfl) agree786 (by decide)
  have p788 : Run _ _ ⟨r787,789,fs,e788⟩ := p787.snoc (step788)
  let r789 := Spec.set r787 1 (r787 6)
  have p789 : Run _ _ ⟨r789,790,fs,e788⟩ := p788.snoc (movReg 789 1 6 _ _ _ lean_farms_789)
  have base790 : r789 10 = 0x200002000 := abi.sp
  have addr790 : r789 10 + 0xfffffffffffffed0 = 0x200001ed0 := by rw [base790]; decide
  have val790 : e788.readU64 0x200001ed0 = (dataPtr s + dataLen s) := by exact wrote788
  let r790 := Spec.set r789 2 (dataPtr s + dataLen s)
  have p790 : Run _ _ ⟨r790,791,fs,e788⟩ := p789.snoc (loadWord 790 2 10 _ _ _ r789 fs e788 lean_farms_790 addr790 val790)
  refine ⟨_,p790,⟨rfl,abi.stack,(fun _ => abi.arg1),rfl,abi.sp,?_,agree788⟩⟩
  have slot776 : e788.readU64 0x200001ef0 = (entry s 2) := by rw [away788 _ (by unfold Far; decide)]; rw [away786 _ (by unfold Far; decide)]; rw [away784 _ (by unfold Far; decide)]; rw [away782 _ (by unfold Far; decide)]; rw [away780 _ (by unfold Far; decide)]; rw [away777 _ (by unfold Far; decide)]; exact wrote776
  have slot777 : e788.readU64 0x200001ee8 = (entry s 3) := by rw [away788 _ (by unfold Far; decide)]; rw [away786 _ (by unfold Far; decide)]; rw [away784 _ (by unfold Far; decide)]; rw [away782 _ (by unfold Far; decide)]; rw [away780 _ (by unfold Far; decide)]; exact wrote777
  have slot780 : e788.readU64 0x200001ec8 = (entry s 4) := by rw [away788 _ (by unfold Far; decide)]; rw [away786 _ (by unfold Far; decide)]; rw [away784 _ (by unfold Far; decide)]; rw [away782 _ (by unfold Far; decide)]; exact wrote780
  have slot782 : e788.readU64 0x200001eb8 = (entry s 5) := by rw [away788 _ (by unfold Far; decide)]; rw [away786 _ (by unfold Far; decide)]; rw [away784 _ (by unfold Far; decide)]; exact wrote782
  have slot784 : e788.readU64 0x200001ee0 = (entry s 6) := by rw [away788 _ (by unfold Far; decide)]; rw [away786 _ (by unfold Far; decide)]; exact wrote784
  have slot786 : e788.readU64 0x200001ed8 = (entry s 7) := by rw [away788 _ (by unfold Far; decide)]; exact wrote786
  have slot788 : e788.readU64 0x200001ed0 = (dataPtr s + dataLen s) := by exact wrote788
  exact ⟨abi.arg1,abi.arg2,slot776,slot777,slot780,slot782,slot784,slot786,slot788⟩
end FarmAudit.Guard
