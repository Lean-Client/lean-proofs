import FarmAudit.FarmEntryPoints
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser
theorem enter_stake (abi : HandlerABI .stake s m) :
    ∃ v, Run 16 m v ∧ Before .stake s v := by
  obtain ⟨r,pc,fs,e⟩ := m
  have pcEq : pc = 1212 := abi.pc
  subst pc
  obtain ⟨w0,w1,w2,w3,w4⟩ := abi.extra
  have path := Run.zero (Mach.mk r 1212 fs e)
  let r1212 := Spec.set r 6 (r 1)
  have p1212 : Run _ _ ⟨r1212,1213,fs,e⟩ := path.snoc (movReg 1212 6 1 _ _ _ lean_farms_1212)
  let r1213 := Spec.set r1212 7 (r1212 2)
  have p1213 : Run _ _ ⟨r1213,1214,fs,e⟩ := p1212.snoc (movReg 1213 7 2 _ _ _ lean_farms_1213)
  let r1214 := Spec.set r1213 8 (r1213 3)
  have p1214 : Run _ _ ⟨r1214,1215,fs,e⟩ := p1213.snoc (movReg 1214 8 3 _ _ _ lean_farms_1214)
  have base1215 : r1214 10 = 0x200002000 := abi.sp
  have addr1215 : r1214 10 + 0xffffffffffffff68 = 0x200001f68 := by rw [base1215]; decide
  obtain ⟨e1215,step1215,agree1215,wrote1215,away1215⟩ := spillFrame 1215 10 4 r1214 fs _ _ (entry s 3) e lean_farms_1215 addr1215 (abi.arg4) abi.inputs (by decide)
  have p1215 : Run _ _ ⟨r1214,1216,fs,e1215⟩ := p1214.snoc (step1215)
  let r1216 := Spec.set r1214 1 (r1214 5)
  have p1216 : Run _ _ ⟨r1216,1217,fs,e1215⟩ := p1215.snoc (movReg 1216 1 5 _ _ _ lean_farms_1216)
  have base1217 : r1216 1 = 0x200000fd8 := abi.blockPtr
  have addr1217 : r1216 1 + 0x0 = 0x200000fd8 := by rw [base1217]; decide
  have val1217 : e1215.readU64 0x200000fd8 = (entry s 4) := by rw [away1215 _ (by unfold Far; decide)]; exact w0
  let r1217 := Spec.set r1216 0 (entry s 4)
  have p1217 : Run _ _ ⟨r1217,1218,fs,e1215⟩ := p1216.snoc (loadWord 1217 0 1 _ _ _ r1216 fs e1215 lean_farms_1217 addr1217 val1217)
  have base1218 : r1217 10 = 0x200002000 := abi.sp
  have addr1218 : r1217 10 + 0xffffffffffffff88 = 0x200001f88 := by rw [base1218]; decide
  obtain ⟨e1218,step1218,agree1218,wrote1218,away1218⟩ := spillFrame 1218 10 0 r1217 fs _ _ (entry s 4) e1215 lean_farms_1218 addr1218 (rfl) agree1215 (by decide)
  have p1218 : Run _ _ ⟨r1217,1219,fs,e1218⟩ := p1217.snoc (step1218)
  have base1219 : r1217 1 = 0x200000fd8 := abi.blockPtr
  have addr1219 : r1217 1 + 0x8 = 0x200000fe0 := by rw [base1219]; decide
  have val1219 : e1218.readU64 0x200000fe0 = (entry s 5) := by rw [away1218 _ (by unfold Far; decide)]; rw [away1215 _ (by unfold Far; decide)]; exact w1
  let r1219 := Spec.set r1217 0 (entry s 5)
  have p1219 : Run _ _ ⟨r1219,1220,fs,e1218⟩ := p1218.snoc (loadWord 1219 0 1 _ _ _ r1217 fs e1218 lean_farms_1219 addr1219 val1219)
  have base1220 : r1219 10 = 0x200002000 := abi.sp
  have addr1220 : r1219 10 + 0xffffffffffffff80 = 0x200001f80 := by rw [base1220]; decide
  obtain ⟨e1220,step1220,agree1220,wrote1220,away1220⟩ := spillFrame 1220 10 0 r1219 fs _ _ (entry s 5) e1218 lean_farms_1220 addr1220 (rfl) agree1218 (by decide)
  have p1220 : Run _ _ ⟨r1219,1221,fs,e1220⟩ := p1219.snoc (step1220)
  have base1221 : r1219 1 = 0x200000fd8 := abi.blockPtr
  have addr1221 : r1219 1 + 0x10 = 0x200000fe8 := by rw [base1221]; decide
  have val1221 : e1220.readU64 0x200000fe8 = (entry s 7) := by rw [away1220 _ (by unfold Far; decide)]; rw [away1218 _ (by unfold Far; decide)]; rw [away1215 _ (by unfold Far; decide)]; exact w2
  let r1221 := Spec.set r1219 0 (entry s 7)
  have p1221 : Run _ _ ⟨r1221,1222,fs,e1220⟩ := p1220.snoc (loadWord 1221 0 1 _ _ _ r1219 fs e1220 lean_farms_1221 addr1221 val1221)
  have base1222 : r1221 10 = 0x200002000 := abi.sp
  have addr1222 : r1221 10 + 0xffffffffffffff78 = 0x200001f78 := by rw [base1222]; decide
  obtain ⟨e1222,step1222,agree1222,wrote1222,away1222⟩ := spillFrame 1222 10 0 r1221 fs _ _ (entry s 7) e1220 lean_farms_1222 addr1222 (rfl) agree1220 (by decide)
  have p1222 : Run _ _ ⟨r1221,1223,fs,e1222⟩ := p1221.snoc (step1222)
  have base1223 : r1221 1 = 0x200000fd8 := abi.blockPtr
  have addr1223 : r1221 1 + 0x18 = 0x200000ff0 := by rw [base1223]; decide
  have val1223 : e1222.readU64 0x200000ff0 = (dataPtr s + dataLen s) := by rw [away1222 _ (by unfold Far; decide)]; rw [away1220 _ (by unfold Far; decide)]; rw [away1218 _ (by unfold Far; decide)]; rw [away1215 _ (by unfold Far; decide)]; exact w3
  let r1223 := Spec.set r1221 0 (dataPtr s + dataLen s)
  have p1223 : Run _ _ ⟨r1223,1224,fs,e1222⟩ := p1222.snoc (loadWord 1223 0 1 _ _ _ r1221 fs e1222 lean_farms_1223 addr1223 val1223)
  have base1224 : r1223 10 = 0x200002000 := abi.sp
  have addr1224 : r1223 10 + 0xffffffffffffff70 = 0x200001f70 := by rw [base1224]; decide
  obtain ⟨e1224,step1224,agree1224,wrote1224,away1224⟩ := spillFrame 1224 10 0 r1223 fs _ _ (dataPtr s + dataLen s) e1222 lean_farms_1224 addr1224 (rfl) agree1222 (by decide)
  have p1224 : Run _ _ ⟨r1223,1225,fs,e1224⟩ := p1223.snoc (step1224)
  have base1225 : r1223 1 = 0x200000fd8 := abi.blockPtr
  have addr1225 : r1223 1 + 0x20 = 0x200000ff8 := by rw [base1225]; decide
  have val1225 : e1224.readU64 0x200000ff8 = (s.readU64 (dataPtr s+1)) := by rw [away1224 _ (by unfold Far; decide)]; rw [away1222 _ (by unfold Far; decide)]; rw [away1220 _ (by unfold Far; decide)]; rw [away1218 _ (by unfold Far; decide)]; rw [away1215 _ (by unfold Far; decide)]; exact w4
  let r1225 := Spec.set r1223 9 (s.readU64 (dataPtr s+1))
  have p1225 : Run _ _ ⟨r1225,1226,fs,e1224⟩ := p1224.snoc (loadWord 1225 9 1 _ _ _ r1223 fs e1224 lean_farms_1225 addr1225 val1225)
  let r1226 := Spec.set r1225 1 (r1225 6)
  have p1226 : Run _ _ ⟨r1226,1227,fs,e1224⟩ := p1225.snoc (movReg 1226 1 6 _ _ _ lean_farms_1226)
  have base1227 : r1226 10 = 0x200002000 := abi.sp
  have addr1227 : r1226 10 + 0xffffffffffffff70 = 0x200001f70 := by rw [base1227]; decide
  have val1227 : e1224.readU64 0x200001f70 = (dataPtr s + dataLen s) := by exact wrote1224
  let r1227 := Spec.set r1226 2 (dataPtr s + dataLen s)
  have p1227 : Run _ _ ⟨r1227,1228,fs,e1224⟩ := p1226.snoc (loadWord 1227 2 10 _ _ _ r1226 fs e1224 lean_farms_1227 addr1227 val1227)
  refine ⟨_,p1227,⟨rfl,abi.stack,(fun _ => abi.arg1),rfl,abi.sp,?_,agree1224⟩⟩
  have slot1215 : e1224.readU64 0x200001f68 = (entry s 3) := by rw [away1224 _ (by unfold Far; decide)]; rw [away1222 _ (by unfold Far; decide)]; rw [away1220 _ (by unfold Far; decide)]; rw [away1218 _ (by unfold Far; decide)]; exact wrote1215
  have slot1218 : e1224.readU64 0x200001f88 = (entry s 4) := by rw [away1224 _ (by unfold Far; decide)]; rw [away1222 _ (by unfold Far; decide)]; rw [away1220 _ (by unfold Far; decide)]; exact wrote1218
  have slot1220 : e1224.readU64 0x200001f80 = (entry s 5) := by rw [away1224 _ (by unfold Far; decide)]; rw [away1222 _ (by unfold Far; decide)]; exact wrote1220
  have slot1222 : e1224.readU64 0x200001f78 = (entry s 7) := by rw [away1224 _ (by unfold Far; decide)]; exact wrote1222
  have slot1224 : e1224.readU64 0x200001f70 = (dataPtr s + dataLen s) := by exact wrote1224
  exact ⟨abi.arg1,abi.arg2,abi.arg3,rfl,slot1215,slot1218,slot1220,slot1222,slot1224⟩
end FarmAudit.Guard
