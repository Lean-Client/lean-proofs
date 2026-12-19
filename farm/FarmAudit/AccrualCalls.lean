import FarmAudit.ClaimProduct
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser

theorem BeforeAccrue.regs (ctx : BeforeAccrue s r fs e) (keep : ∀ i, 6 ≤ i → u i = r i) :
    BeforeAccrue s u fs e :=
  ⟨(keep 10 (by decide)).trans ctx.sp,(keep 7 (by decide)).trans ctx.pos,
   (keep 6 (by decide)).trans ctx.farm,(keep 9 (by decide)).trans ctx.accLow,
   ctx.accHigh,ctx.total,ctx.effective,ctx.last,ctx.returns,ctx.input,ctx.handler⟩

/-- Contents and preserved accounts after writing the emission to the stack. -/
theorem store_emission (ctx : BeforeAccrue s r fs e) (v : UInt64) :
    BeforeAccrue s r fs (e.writeU64 0x200001e98 v) := by
  refine ⟨ctx.sp,ctx.pos,ctx.farm,ctx.accLow,?_,?_,?_,?_,ctx.returns,?_,ctx.handler⟩
  all_goals first | exact input_spill ctx.input _ _ (by decide)
                  | rw [r64_w64_far (by unfold Far; decide)]; first
                    | exact ctx.accHigh | exact ctx.total | exact ctx.effective | exact ctx.last

/-- Register and stack preconditions for the two internal calls. -/
structure CallInputs (s : SvmState) (v : Mach) : Prop where
  input : InputAgrees s v.env
  handler : v.env.cpiHandler = s.cpiHandler
  pos : v.reg 7 = entry s 1
  farm : v.reg 6 = entry s 0
  accLow : v.reg 9 = s.readU64 (entry s 0+208)
  accHigh : v.env.readU64 0x200001eb0 = s.readU64 (entry s 0+216)
  sp : v.reg 10 = 0x200003000

def SettleArgs (s : SvmState) (v : Mach) (ret : Nat) : Prop :=
  v.pc = 707 ∧ v.frames.map Frame.ret = [ret,147] ∧ v.reg 1 = entry s 1 + 88 ∧
  v.reg 2 = s.readU64 (entry s 0+208) ∧ v.reg 3 = s.readU64 (entry s 0+216) ∧
  v.reg 4 = 0x200001fd0 ∧ CallInputs s v

def MulDivArgs (s : SvmState) (v : Mach) : Prop :=
  v.pc = 667 ∧ v.frames.map Frame.ret = [871,147] ∧
  v.reg 1 = emissionWord s % farmTotal s ∧ v.reg 2 = 0xffffffffffffffff ∧
  v.reg 3 = farmTotal s ∧ v.reg 4 = 0x200001f60 ∧
  v.env.readU64 0x200001e98 = emissionWord s ∧ CallInputs s v

theorem settle_call (r : Nat → UInt64) (pc : Nat) (sel : pc = 1032 ∨ pc = 1093)
    (ctx : BeforeAccrue s r fs e) : ∃ v, Run 7 ⟨r,pc,fs,e⟩ v ∧ SettleArgs s v (pc+7) := by
  have depth := congrArg List.length ctx.returns
  have safe : ¬ fs.length + 1 ≥ 64 := by simp at depth; omega
  have adr : r 10 + 0xfffffffffffffeb0 = 0x200001eb0 := by rw [ctx.sp]; decide
  have out : r 10 + 0xffffffffffffffd0 = 0x200001fd0 := by rw [ctx.sp]; decide
  let a := Spec.set r 1 (r 7)
  let b := Spec.set a 1 (r 7+88)
  let c := Spec.set b 4 (r 10)
  let d := Spec.set c 4 0x200001fd0
  let k := Spec.set d 2 (r 9)
  let t := Spec.set k 3 (s.readU64 (entry s 0+216))
  let v := Mach.mk (Spec.set t 10 (r 10+4096)) 707 (⟨r 6,r 7,r 8,r 9,r 10,pc+7⟩::fs) e
  refine ⟨v,?_,rfl,by simp [v,ctx.returns],congrArg (· + 88) ctx.pos,ctx.accLow,rfl,rfl,
    ctx.input,ctx.handler,ctx.pos,ctx.farm,ctx.accLow,ctx.accHigh,?_⟩
  · have path := Run.zero (Mach.mk r pc fs e)
    have pa : Run 1 _ ⟨a,pc+1,fs,e⟩ := path.snoc (by rcases sel with rfl|rfl <;> simp [step,Src.get,alu64,a])
    have pb : Run 2 _ ⟨b,pc+2,fs,e⟩ := pa.snoc (by rcases sel with rfl|rfl <;> simp [step,Src.get,alu64,b,a,Spec.set])
    have pc' : Run 3 _ ⟨c,pc+3,fs,e⟩ := pb.snoc (by rcases sel with rfl|rfl <;> simp [step,Src.get,alu64,c,b,a,Spec.set])
    have pd : Run 4 _ ⟨d,pc+4,fs,e⟩ := pc'.snoc (by rcases sel with rfl|rfl <;> simp [step,Src.get,alu64,d,c,Spec.set,out])
    have pk : Run 5 _ ⟨k,pc+5,fs,e⟩ := pd.snoc (by rcases sel with rfl|rfl <;> simp [step,Src.get,alu64,k,d,c,b,a,Spec.set])
    have pt : Run 6 _ ⟨t,pc+6,fs,e⟩ := pk.snoc (by rcases sel with rfl|rfl <;> simp [step,load,t,k,d,c,b,a,Spec.set,adr,ctx.accHigh])
    exact pt.snoc (by rcases sel with rfl|rfl <;> simp [step,v,t,k,d,c,b,a,Spec.set,safe])
  · change r 10+4096 = _; rw [ctx.sp]; decide

theorem mul_call (r : Nat → UInt64) (ctx : BeforeAccrue s r fs e)
    (nz : farmTotal s ≠ 0) (em : e.readU64 0x200001e98 = emissionWord s) :
    ∃ v, Run 11 ⟨r,859,fs,e⟩ v ∧ MulDivArgs s v := by
  have depth := congrArg List.length ctx.returns
  have safe : ¬ fs.length + 1 ≥ 64 := by simp at depth; omega
  have total : r 10 + 0xfffffffffffffea8 = 0x200001ea8 := by rw [ctx.sp]; decide
  have addr : r 10 + 0xfffffffffffffe98 = 0x200001e98 := by rw [ctx.sp]; decide
  have out : r 10 + 0xffffffffffffff60 = 0x200001f60 := by rw [ctx.sp]; decide
  let a := Spec.set r 0 (farmTotal s)
  let b := Spec.set a 1 (emissionWord s)
  let c := Spec.set b 5 (farmTotal s)
  let d := Spec.set c 1 (emissionWord s % farmTotal s)
  let f := Spec.set d 4 (r 10)
  let g := Spec.set f 4 0x200001f60
  let k := Spec.set g 2 0xffffffffffffffff
  let t := Spec.set k 3 (farmTotal s)
  let v := Mach.mk (Spec.set t 10 (r 10+4096)) 667 (⟨r 6,r 7,r 8,r 9,r 10,871⟩::fs) e
  have p := Run.zero (Mach.mk r 859 fs e)
  have p1 : Run 1 _ ⟨a,860,fs,e⟩ := p.snoc (loadWord 859 0 10 _ _ _ _ _ _ lean_farms_859 total ctx.total)
  have p2 : Run 2 _ ⟨a,861,fs,e⟩ := p1.snoc (by simp [step,jumpTaken,Src.get,a,Spec.set,nz])
  have p3 : Run 3 _ ⟨b,862,fs,e⟩ := p2.snoc (loadWord 861 1 10 _ _ _ _ _ _ lean_farms_861 addr em)
  have p4 : Run 4 _ ⟨c,863,fs,e⟩ := p3.snoc (loadWord 862 5 10 _ _ _ _ _ _ lean_farms_862 total ctx.total)
  have p5 : Run 5 _ ⟨d,864,fs,e⟩ := p4.snoc (by simp [step,alu64,Src.get,d,c,b,Spec.set,nz])
  have p6 : Run 6 _ ⟨d,866,fs,e⟩ := p5.snoc (by simp [step])
  have p7 : Run 7 _ ⟨f,867,fs,e⟩ := p6.snoc (by simp [step,alu64,Src.get,f,d,c,b,a,Spec.set])
  have p8 : Run 8 _ ⟨g,868,fs,e⟩ := p7.snoc (by simp [step,alu64,Src.get,g,f,Spec.set,out])
  have p9 : Run 9 _ ⟨k,869,fs,e⟩ := p8.snoc (by simp [step,alu64,Src.get,k])
  have p10 : Run 10 _ ⟨t,870,fs,e⟩ := p9.snoc (loadWord 869 3 10 _ _ _ _ _ _ lean_farms_869 total ctx.total)
  have full : Run 11 _ v := p10.snoc (by simp [step,v,t,k,g,f,d,c,b,a,Spec.set,safe])
  exact ⟨v,full,rfl,by simp [v,ctx.returns],rfl,rfl,rfl,rfl,em,
    ctx.input,ctx.handler,ctx.pos,ctx.farm,ctx.accLow,ctx.accHigh,by change r 10+4096 = _; rw [ctx.sp]; decide⟩
end FarmAudit.Guard
