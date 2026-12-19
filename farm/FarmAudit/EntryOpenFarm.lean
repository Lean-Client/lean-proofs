import FarmAudit.FarmEntryPoints
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser
theorem enter_openFarm (abi : HandlerABI .openFarm s m) :
    ∃ v, Run 15 m v ∧ Before .openFarm s v := by
  obtain ⟨r,pc,fs,e⟩ := m
  have pcEq : pc = 1736 := abi.pc
  subst pc
  obtain ⟨w0,w1,w2,w3,w4,w5⟩ := abi.extra
  have path := Run.zero (Mach.mk r 1736 fs e)
  let r1736 := Spec.set r 6 (r 1)
  have p1736 : Run _ _ ⟨r1736,1737,fs,e⟩ := path.snoc (movReg 1736 6 1 _ _ _ lean_farms_1736)
  have base1737 : r1736 10 = 0x200002000 := abi.sp
  have addr1737 : r1736 10 + 0xffffffffffffff48 = 0x200001f48 := by rw [base1737]; decide
  obtain ⟨e1737,step1737,agree1737,wrote1737,away1737⟩ := spillFrame 1737 10 2 r1736 fs _ _ (entry s 1) e lean_farms_1737 addr1737 (abi.arg2) abi.inputs (by decide)
  have p1737 : Run _ _ ⟨r1736,1738,fs,e1737⟩ := p1736.snoc (step1737)
  have base1738 : r1736 10 = 0x200002000 := abi.sp
  have addr1738 : r1736 10 + 0xffffffffffffff30 = 0x200001f30 := by rw [base1738]; decide
  obtain ⟨e1738,step1738,agree1738,wrote1738,away1738⟩ := spillFrame 1738 10 3 r1736 fs _ _ (entry s 2) e1737 lean_farms_1738 addr1738 (abi.arg3) agree1737 (by decide)
  have p1738 : Run _ _ ⟨r1736,1739,fs,e1738⟩ := p1737.snoc (step1738)
  let r1739 := Spec.set r1736 9 (r1736 4)
  have p1739 : Run _ _ ⟨r1739,1740,fs,e1738⟩ := p1738.snoc (movReg 1739 9 4 _ _ _ lean_farms_1739)
  let r1740 := Spec.set r1739 1 (r1739 5)
  have p1740 : Run _ _ ⟨r1740,1741,fs,e1738⟩ := p1739.snoc (movReg 1740 1 5 _ _ _ lean_farms_1740)
  have base1741 : r1740 1 = 0x200000fd0 := abi.blockPtr
  have addr1741 : r1740 1 + 0x0 = 0x200000fd0 := by rw [base1741]; decide
  have val1741 : e1738.readU64 0x200000fd0 = (entry s 4) := by rw [away1738 _ (by unfold Far; decide)]; rw [away1737 _ (by unfold Far; decide)]; exact w0
  let r1741 := Spec.set r1740 0 (entry s 4)
  have p1741 : Run _ _ ⟨r1741,1742,fs,e1738⟩ := p1740.snoc (loadWord 1741 0 1 _ _ _ r1740 fs e1738 lean_farms_1741 addr1741 val1741)
  have base1742 : r1741 10 = 0x200002000 := abi.sp
  have addr1742 : r1741 10 + 0xffffffffffffff28 = 0x200001f28 := by rw [base1742]; decide
  obtain ⟨e1742,step1742,agree1742,wrote1742,away1742⟩ := spillFrame 1742 10 0 r1741 fs _ _ (entry s 4) e1738 lean_farms_1742 addr1742 (rfl) agree1738 (by decide)
  have p1742 : Run _ _ ⟨r1741,1743,fs,e1742⟩ := p1741.snoc (step1742)
  have base1743 : r1741 1 = 0x200000fd0 := abi.blockPtr
  have addr1743 : r1741 1 + 0x8 = 0x200000fd8 := by rw [base1743]; decide
  have val1743 : e1742.readU64 0x200000fd8 = (entry s 5) := by rw [away1742 _ (by unfold Far; decide)]; rw [away1738 _ (by unfold Far; decide)]; rw [away1737 _ (by unfold Far; decide)]; exact w1
  let r1743 := Spec.set r1741 0 (entry s 5)
  have p1743 : Run _ _ ⟨r1743,1744,fs,e1742⟩ := p1742.snoc (loadWord 1743 0 1 _ _ _ r1741 fs e1742 lean_farms_1743 addr1743 val1743)
  have base1744 : r1743 10 = 0x200002000 := abi.sp
  have addr1744 : r1743 10 + 0xffffffffffffff40 = 0x200001f40 := by rw [base1744]; decide
  obtain ⟨e1744,step1744,agree1744,wrote1744,away1744⟩ := spillFrame 1744 10 0 r1743 fs _ _ (entry s 5) e1742 lean_farms_1744 addr1744 (rfl) agree1742 (by decide)
  have p1744 : Run _ _ ⟨r1743,1745,fs,e1744⟩ := p1743.snoc (step1744)
  have base1745 : r1743 1 = 0x200000fd0 := abi.blockPtr
  have addr1745 : r1743 1 + 0x10 = 0x200000fe0 := by rw [base1745]; decide
  have val1745 : e1744.readU64 0x200000fe0 = (entry s 6) := by rw [away1744 _ (by unfold Far; decide)]; rw [away1742 _ (by unfold Far; decide)]; rw [away1738 _ (by unfold Far; decide)]; rw [away1737 _ (by unfold Far; decide)]; exact w2
  let r1745 := Spec.set r1743 0 (entry s 6)
  have p1745 : Run _ _ ⟨r1745,1746,fs,e1744⟩ := p1744.snoc (loadWord 1745 0 1 _ _ _ r1743 fs e1744 lean_farms_1745 addr1745 val1745)
  have base1746 : r1745 10 = 0x200002000 := abi.sp
  have addr1746 : r1745 10 + 0xffffffffffffff38 = 0x200001f38 := by rw [base1746]; decide
  obtain ⟨e1746,step1746,agree1746,wrote1746,away1746⟩ := spillFrame 1746 10 0 r1745 fs _ _ (entry s 6) e1744 lean_farms_1746 addr1746 (rfl) agree1744 (by decide)
  have p1746 : Run _ _ ⟨r1745,1747,fs,e1746⟩ := p1745.snoc (step1746)
  have base1747 : r1745 1 = 0x200000fd0 := abi.blockPtr
  have addr1747 : r1745 1 + 0x18 = 0x200000fe8 := by rw [base1747]; decide
  have val1747 : e1746.readU64 0x200000fe8 = (entry s 7) := by rw [away1746 _ (by unfold Far; decide)]; rw [away1744 _ (by unfold Far; decide)]; rw [away1742 _ (by unfold Far; decide)]; rw [away1738 _ (by unfold Far; decide)]; rw [away1737 _ (by unfold Far; decide)]; exact w3
  let r1747 := Spec.set r1745 8 (entry s 7)
  have p1747 : Run _ _ ⟨r1747,1748,fs,e1746⟩ := p1746.snoc (loadWord 1747 8 1 _ _ _ r1745 fs e1746 lean_farms_1747 addr1747 val1747)
  have base1748 : r1747 1 = 0x200000fd0 := abi.blockPtr
  have addr1748 : r1747 1 + 0x20 = 0x200000ff0 := by rw [base1748]; decide
  have val1748 : e1746.readU64 0x200000ff0 = (dataPtr s + dataLen s) := by rw [away1746 _ (by unfold Far; decide)]; rw [away1744 _ (by unfold Far; decide)]; rw [away1742 _ (by unfold Far; decide)]; rw [away1738 _ (by unfold Far; decide)]; rw [away1737 _ (by unfold Far; decide)]; exact w4
  let r1748 := Spec.set r1747 2 (dataPtr s + dataLen s)
  have p1748 : Run _ _ ⟨r1748,1749,fs,e1746⟩ := p1747.snoc (loadWord 1748 2 1 _ _ _ r1747 fs e1746 lean_farms_1748 addr1748 val1748)
  have base1749 : r1748 1 = 0x200000fd0 := abi.blockPtr
  have addr1749 : r1748 1 + 0x28 = 0x200000ff8 := by rw [base1749]; decide
  have val1749 : e1746.readU64 0x200000ff8 = (dataPtr s) := by rw [away1746 _ (by unfold Far; decide)]; rw [away1744 _ (by unfold Far; decide)]; rw [away1742 _ (by unfold Far; decide)]; rw [away1738 _ (by unfold Far; decide)]; rw [away1737 _ (by unfold Far; decide)]; exact w5
  let r1749 := Spec.set r1748 0 (dataPtr s)
  have p1749 : Run _ _ ⟨r1749,1750,fs,e1746⟩ := p1748.snoc (loadWord 1749 0 1 _ _ _ r1748 fs e1746 lean_farms_1749 addr1749 val1749)
  have base1750 : r1749 10 = 0x200002000 := abi.sp
  have addr1750 : r1749 10 + 0xffffffffffffff18 = 0x200001f18 := by rw [base1750]; decide
  obtain ⟨e1750,step1750,agree1750,wrote1750,away1750⟩ := spillFrame 1750 10 0 r1749 fs _ _ (dataPtr s) e1746 lean_farms_1750 addr1750 (rfl) agree1746 (by decide)
  have p1750 : Run _ _ ⟨r1749,1751,fs,e1750⟩ := p1749.snoc (step1750)
  refine ⟨_,p1750,⟨rfl,abi.stack,(by simp),rfl,abi.sp,?_,agree1750⟩⟩
  have slot1737 : e1750.readU64 0x200001f48 = (entry s 1) := by rw [away1750 _ (by unfold Far; decide)]; rw [away1746 _ (by unfold Far; decide)]; rw [away1744 _ (by unfold Far; decide)]; rw [away1742 _ (by unfold Far; decide)]; rw [away1738 _ (by unfold Far; decide)]; exact wrote1737
  have slot1738 : e1750.readU64 0x200001f30 = (entry s 2) := by rw [away1750 _ (by unfold Far; decide)]; rw [away1746 _ (by unfold Far; decide)]; rw [away1744 _ (by unfold Far; decide)]; rw [away1742 _ (by unfold Far; decide)]; exact wrote1738
  have slot1742 : e1750.readU64 0x200001f28 = (entry s 4) := by rw [away1750 _ (by unfold Far; decide)]; rw [away1746 _ (by unfold Far; decide)]; rw [away1744 _ (by unfold Far; decide)]; exact wrote1742
  have slot1744 : e1750.readU64 0x200001f40 = (entry s 5) := by rw [away1750 _ (by unfold Far; decide)]; rw [away1746 _ (by unfold Far; decide)]; exact wrote1744
  have slot1746 : e1750.readU64 0x200001f38 = (entry s 6) := by rw [away1750 _ (by unfold Far; decide)]; exact wrote1746
  have slot1750 : e1750.readU64 0x200001f18 = (dataPtr s) := by exact wrote1750
  exact ⟨abi.arg1,abi.arg4,rfl,slot1737,slot1738,slot1742,slot1744,slot1746,slot1750⟩
end FarmAudit.Guard
