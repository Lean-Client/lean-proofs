import FarmAudit.ClaimFraction
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser

theorem claim_fraction_from_entry (hm : Machine s pid) (ld : Loads c s)
    (tag : s.mem (dataPtr s) = 2) (ok : (ofBuild lean_farms).run s after)
    (active : ¬ effectiveSlot s ≤ farmLast s) (nz : farmTotal s ≠ 0) :
    ∃ m : Mach, m.pc = 871 ∧ m.reg 0 = 0 ∧
      (m.env.readU64 0x200001f60).toNat = fractionNat s ∧ Finishes m after := by
  obtain ⟨_,_,_,_,_,v,_,_,call,finish⟩ := claim_call_from_entry hm ld tag ok
  simp only [ClaimCall,active,nz,ite_false] at call
  obtain ⟨⟨pc,frames,a,b,c,out,_,info⟩,_⟩ := call
  obtain ⟨r,pc',fs,e⟩ := v
  change pc' = 667 at pc
  subst pc'
  change fs.map Frame.ret = [871,147] at frames
  cases fs with
  | nil => cases frames
  | cons f fs =>
    obtain ⟨rt,rest⟩ := List.cons.inj frames
    have depth := congrArg List.length rest
    simp only [List.length_map,List.length_cons,List.length_nil] at depth
    obtain ⟨_,hh⟩ := finish
    obtain ⟨z,hz,u,u0,_,_,_,_,_,tail⟩ := fraction_return r depth a b c out info.sp nz (runI_halts hh)
    refine ⟨⟨u,f.ret,fs,fractionEnv s e z⟩,rt,u0,?_,halts_run tail⟩
    change ((fractionEnv s e z).readU64 0x200001f60).toNat = _
    unfold fractionEnv
    split <;> rw [Kit.readU64_writeU64_same] <;> exact hz
end FarmAudit.Guard
