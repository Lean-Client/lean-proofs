import FarmAudit.PayWindow
namespace FarmAudit.Guard.Pay
open LeanSVM Spec Spec.Built FarmSafety Parser

def Ready871 (s after : SvmState) : Prop :=
  ∃ r fs e z, BeforeAccrue s r fs e ∧ Wire s e ∧ r 8 = paid s ∧ r 0 = 0 ∧
    e.readU64 0x200001f60 = z ∧ z.toNat = fractionNat s ∧
    e.readU64 0x200001e98 = emissionWord s ∧ Finishes ⟨r,871,fs,e⟩ after

private theorem fraction_far (a : UInt64) (h : Far a 8 0x200001f60 8) (g : Far a 8 0x200002ff8 8) :
    (fractionEnv s e z).readU64 a = e.readU64 a := by
  unfold fractionEnv
  split <;> rw [r64_w64_far h]
  exact r64_w64_far g

private theorem mul_resume (r : Nat → UInt64) (ctx : BeforeAccrue s r fs e)
    (wire : Wire s e) (pd : r 8 = paid s) (nz : farmTotal s ≠ 0) (em : e.readU64 0x200001e98 = emissionWord s) :
    Finishes ⟨r,859,fs,e⟩ after → Ready871 s after := by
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
  intro ok
  obtain ⟨_,hh⟩ := finish_tail full ok
  have sp : v.reg 10 = 0x200003000 := by change r 10+4096 = _; rw [ctx.sp]; decide
  obtain ⟨z,hz,u,u0,u6,u7,u8,u9,u10,tail⟩ := fraction_return v.reg (by simpa using depth) rfl rfl rfl rfl sp nz (runI_halts hh)
  let env := fractionEnv s e z
  have input : InputAgrees s env := by
    unfold env fractionEnv
    split
    · exact input_spill ctx.input _ _ (by decide)
    · exact input_spill (input_spill ctx.input _ _ (by decide)) _ _ (by decide)
  have handler : env.cpiHandler = s.cpiHandler := by unfold env fractionEnv; split <;> exact ctx.handler
  have ctx' : BeforeAccrue s u fs env := by
    refine ⟨u10.trans ctx.sp,u7.trans ctx.pos,u6.trans ctx.farm,u9.trans ctx.accLow,?_,?_,?_,?_,ctx.returns,input,handler⟩
    all_goals unfold env; rw [ fraction_far _ (by unfold Far; decide) (by unfold Far; decide)]
    all_goals first | exact ctx.accHigh | exact ctx.total | exact ctx.effective | exact ctx.last
  refine ⟨u,fs,env,z,ctx',fun i => (fraction_far _ (by cases i <;> unfold Far <;> decide) (by cases i <;> unfold Far <;> decide)).trans (wire i),u8.trans pd,u0,?_,hz,?_,halts_run tail⟩
  · unfold env fractionEnv; split <;> exact Kit.readU64_writeU64_same ..
  · exact (fraction_far _ (by unfold Far; decide) (by unfold Far; decide)).trans em

private theorem emission_path (r : Nat → UInt64) (ctx : BeforeAccrue s r fs e)
    (wire : Wire s e) (pd : r 8 = paid s) (regRate : r 2 = farmRate s) (regLast : r 5 = farmLast s)
    (ok : Finishes ⟨r,844,fs,e⟩ after) :
    ∃ n u t, Run n ⟨r,844,fs,e⟩ ⟨u,859,fs,t⟩ ∧ BeforeAccrue s u fs t ∧ Wire s t ∧ u 8 = paid s ∧
      t.readU64 0x200001e98 = emissionWord s ∧
      (emissionWord s).toNat = (farmRate s).toNat * (elapsedWord s).toNat := by
  have p := Run.zero (Mach.mk r 844 fs e)
  have addr : r 10 + 0xfffffffffffffe98 = 0x200001e98 := by rw [ctx.sp]; decide
  by_cases zero : farmRate s = 0
  · have edge : Run 1 _ ⟨r,858,fs,e⟩ := p.snoc (by simp [step,jumpTaken,Src.get,regRate,zero])
    have ez : emissionWord s = 0 := by simp [emissionWord,zero]
    have save : Run 2 _ ⟨r,859,fs,e.writeU64 0x200001e98 0⟩ := edge.snoc (by simp [step,store,Src.get,addr])
    exact ⟨_,_,_,save,store_emission ctx _,wire.write (by intro i; cases i <;> unfold Far <;> decide),pd,by rw [ez]; exact Kit.readU64_writeU64_same ..,by simp [ez,zero]⟩
  · have edge : Run 1 _ ⟨r,845,fs,e⟩ := p.snoc (by simp [step,jumpTaken,Src.get,regRate,zero])
    obtain ⟨_,u,product,reg3,exactE,keep⟩ := product_path r zero regRate regLast ctx (finish_tail edge ok)
    have kept := ctx.regs keep
    let t := e.writeU64 0x200001e98 (emissionWord s)
    have st : step lean_farms.insns ⟨u,856,fs,e⟩ = .running ⟨u,857,fs,t⟩ := by
      simp [step,store,Src.get,t,reg3,keep 10 (by decide),addr]
    have done_ : step lean_farms.insns ⟨u,857,fs,t⟩ = .running ⟨u,859,fs,t⟩ := by simp [step]
    exact ⟨_,_,_,((run_append edge product).snoc st).snoc done_,
      store_emission kept _,wire.write (by intro i; cases i <;> unfold Far <;> decide),(keep 8 (by decide)).trans pd,Kit.readU64_writeU64_same ..,exactE⟩

theorem active_resume (state : AccrualState s m) (wire : Wire s m.env) (pd : m.reg 8 = paid s) (stale : ¬ effectiveSlot s ≤ farmLast s) (empty : farmTotal s ≠ 0) (ok : Finishes m after) :
    Ready871 s after ∧ (emissionWord s).toNat = (farmRate s).toNat * ((effectiveSlot s).toNat - (farmLast s).toNat) := by
  obtain ⟨r,pc,fs,e⟩ := m
  obtain ⟨⟨pcEq,eff,last,rate,farm,pos,sp,ag,handler⟩,effStack,lastStack,total,high,low,ret⟩ := state
  change pc = 841 at pcEq
  subst pc
  have ctx : BeforeAccrue s r fs e := ⟨sp,pos,farm,low,high,total,effStack,lastStack,ret,ag,handler⟩
  have re : r 0 = effectiveSlot s := eff
  have rl : r 5 = farmLast s := last
  have p := Run.zero (Mach.mk r 841 fs e)
  have edge : Run 1 _ ⟨r,842,fs,e⟩ := p.snoc (by simp [step,jumpTaken,Src.get,re,rl,stale])
  let a := Spec.set r 0 (farmTotal s)
  have adr : r 10 + 0xfffffffffffffea8 = 0x200001ea8 := by rw [ctx.sp]; decide
  have ld : Run 2 _ ⟨a,843,fs,e⟩ := edge.snoc (loadWord 842 0 10 _ _ _ _ _ _ lean_farms_842 adr ctx.total)
  have kept : BeforeAccrue s a fs e := ctx.regs (by intro i hi; simp [a,Spec.set,show i ≠ 0 by omega])
  have go : Run 3 _ ⟨a,844,fs,e⟩ := ld.snoc (by simp [step,jumpTaken,Src.get,a,Spec.set,empty])
  obtain ⟨_,u,t,emit,cu,wt,pr,stored,exactE⟩ := emission_path a kept wire pd rate last (finish_tail go ok)
  have order : farmLast s ≤ effectiveSlot s := by exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (Nat.lt_of_not_ge (fun h => stale (UInt64.le_iff_toNat_le.mpr h))))
  have diff := UInt64.toNat_sub_of_le _ _ order
  exact ⟨mul_resume u cu wt pr empty stored (finish_tail (run_append go emit) ok),
    exactE.trans (congrArg ((farmRate s).toNat * ·) diff)⟩

theorem window_from_entry (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 2)
    (ok : (ofBuild lean_farms).run s after) :
    ∃ v, AccrualState s v ∧ Wire s v.env ∧ v.reg 8 = paid s ∧ Finishes v after := by
  obtain ⟨full,op,wire,len,_,_,path,abi,tail⟩ := classify_success s hm.laid ok
  rw [tag] at wire
  cases op with
  | openFarm | stake | exit => contradiction
  | claim =>
    obtain ⟨_,r,f,e,atPos,success⟩ := advance_identity (Or.inl rfl) hm ld full len path abi tail
    have mint : InRegion (entry s 5) := (hm.laid.2 _ (Nat.le_of_lt (full 5 (by decide)).1)).1
    obtain ⟨m,clock,st,w,pr⟩ := Pay.read_claim_clock r mint atPos
    obtain ⟨_,v,window,win,wire,pd⟩ := Pay.prepare_accrual st w pr
    exact ⟨v,win,wire,pd,finish_tail (run_append clock window) success⟩
end FarmAudit.Guard.Pay
