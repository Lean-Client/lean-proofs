import FarmAudit.AccrualCalls
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser

def ClaimCall (s : SvmState) (v : Mach) : Prop :=
  if effectiveSlot s ≤ farmLast s then SettleArgs s v 1100
  else if farmTotal s = 0 then SettleArgs s v 1039
  else MulDivArgs s v ∧ (emissionWord s).toNat =
    (farmRate s).toNat * ((effectiveSlot s).toNat - (farmLast s).toNat)

/-- In either rate case the next common instruction loads the nonzero total. -/
private theorem emission_path (r : Nat → UInt64) (ctx : BeforeAccrue s r fs e)
    (regRate : r 2 = farmRate s) (regLast : r 5 = farmLast s)
    (ok : Finishes ⟨r,844,fs,e⟩ after) :
    ∃ n u t, Run n ⟨r,844,fs,e⟩ ⟨u,859,fs,t⟩ ∧ BeforeAccrue s u fs t ∧
      t.readU64 0x200001e98 = emissionWord s ∧
      (emissionWord s).toNat = (farmRate s).toNat * (elapsedWord s).toNat := by
  have p := Run.zero (Mach.mk r 844 fs e)
  have addr : r 10 + 0xfffffffffffffe98 = 0x200001e98 := by rw [ctx.sp]; decide
  by_cases zero : farmRate s = 0
  · have edge : Run 1 _ ⟨r,858,fs,e⟩ := p.snoc (by simp [step,jumpTaken,Src.get,regRate,zero])
    have ez : emissionWord s = 0 := by simp [emissionWord,zero]
    have save : Run 2 _ ⟨r,859,fs,e.writeU64 0x200001e98 0⟩ := edge.snoc (by simp [step,store,Src.get,addr])
    exact ⟨_,_,_,save,store_emission ctx _,by rw [ez]; exact Kit.readU64_writeU64_same ..,by simp [ez,zero]⟩
  · have edge : Run 1 _ ⟨r,845,fs,e⟩ := p.snoc (by simp [step,jumpTaken,Src.get,regRate,zero])
    obtain ⟨_,u,product,reg3,exactE,keep⟩ := product_path r zero regRate regLast ctx (finish_tail edge ok)
    have kept := ctx.regs keep
    let t := e.writeU64 0x200001e98 (emissionWord s)
    have st : step lean_farms.insns ⟨u,856,fs,e⟩ = .running ⟨u,857,fs,t⟩ := by
      simp [step,store,Src.get,t,reg3,keep 10 (by decide),addr]
    have done_ : step lean_farms.insns ⟨u,857,fs,t⟩ = .running ⟨u,859,fs,t⟩ := by simp [step]
    exact ⟨_,_,_,((run_append edge product).snoc st).snoc done_,
      store_emission kept _,Kit.readU64_writeU64_same ..,exactE⟩

theorem route_accrual (state : AccrualState s m) (ok : Finishes m after) :
    ∃ n v, Run n m v ∧ ClaimCall s v ∧ Finishes v after := by
  obtain ⟨r,pc,fs,e⟩ := m
  obtain ⟨⟨pcEq,eff,last,rate,farm,pos,sp,ag,handler⟩,effStack,lastStack,total,high,low,ret⟩ := state
  change pc = 841 at pcEq
  subst pc
  have ctx : BeforeAccrue s r fs e := ⟨sp,pos,farm,low,high,total,effStack,lastStack,ret,ag,handler⟩
  have re : r 0 = effectiveSlot s := eff
  have rl : r 5 = farmLast s := last
  have p := Run.zero (Mach.mk r 841 fs e)
  by_cases stale : effectiveSlot s ≤ farmLast s
  · have edge : Run 1 _ ⟨r,1093,fs,e⟩ := p.snoc (by simp [step,jumpTaken,Src.get,re,rl,stale])
    obtain ⟨v,tail,args⟩ := settle_call r 1093 (Or.inr rfl) ctx
    have path := run_append edge tail
    exact ⟨_,v,path,by simpa [ClaimCall,stale] using args,finish_tail path ok⟩
  · have edge : Run 1 _ ⟨r,842,fs,e⟩ := p.snoc (by simp [step,jumpTaken,Src.get,re,rl,stale])
    let a := Spec.set r 0 (farmTotal s)
    have adr : r 10 + 0xfffffffffffffea8 = 0x200001ea8 := by rw [ctx.sp]; decide
    have ld : Run 2 _ ⟨a,843,fs,e⟩ := edge.snoc (loadWord 842 0 10 _ _ _ _ _ _ lean_farms_842 adr ctx.total)
    have kept : BeforeAccrue s a fs e := ctx.regs (by intro i hi; simp [a,Spec.set,show i ≠ 0 by omega])
    by_cases empty : farmTotal s = 0
    · have skip : Run 3 _ ⟨a,1032,fs,e⟩ := ld.snoc (by simp [step,jumpTaken,Src.get,a,Spec.set,empty])
      obtain ⟨v,tail,args⟩ := settle_call a 1032 (Or.inl rfl) kept
      have path := run_append skip tail
      exact ⟨_,v,path,by simpa [ClaimCall,stale,empty] using args,finish_tail path ok⟩
    · have go : Run 3 _ ⟨a,844,fs,e⟩ := ld.snoc (by simp [step,jumpTaken,Src.get,a,Spec.set,empty])
      obtain ⟨_,u,t,emit,cu,stored,exactE⟩ := emission_path a kept rate last (finish_tail go ok)
      obtain ⟨v,call,args⟩ := mul_call u cu empty stored
      have path := run_append (run_append go emit) call
      have order : farmLast s ≤ effectiveSlot s := by exact UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (Nat.lt_of_not_ge (fun h => stale (UInt64.le_iff_toNat_le.mpr h))))
      have diff := UInt64.toNat_sub_of_le _ _ order
      exact ⟨_,v,path,by simp only [ClaimCall,stale,empty,ite_false]; exact ⟨args,exactE.trans (congrArg ((farmRate s).toNat * ·) diff)⟩,
        finish_tail path ok⟩

end FarmAudit.Guard
