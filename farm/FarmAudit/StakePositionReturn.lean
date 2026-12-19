import FarmAudit.StakePositionBranch
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser
attribute [local simp] step Src.get alu64 jumpTaken load Spec.set

private def positionSpill (s e : SvmState) := e.writeU64 0x200002ff8 (entry s 0)
def flagWord (fresh : Bool) : UInt64 := if fresh then 1 else 0

private theorem return_flag (back : g.ret = 1262)
    (ready : FlagReady e after g f fresh) :
    ∃ u, u 6 = g.r6 ∧ u 7 = g.r7 ∧ u 8 = g.r8 ∧ u 9 = g.r9 ∧ u 10 = g.r10 ∧
      Finishes ⟨u,1264,[f],e.writeU64 0x200001ff8 (flagWord fresh)⟩ after := by
  obtain ⟨v,outp,h⟩ := ready
  cases fresh
  all_goals
    simp only [Bool.false_eq_true,ite_false,ite_true] at h
    iterate 5 (rw [halts_iff] at h; simp [*,store] at h)
    refine ⟨_,rfl,rfl,rfl,rfl,rfl,halts_run h⟩

structure PositionAt (s after : SvmState) : Prop where
  tail : ∃ r f z e fresh, f.ret = 168 ∧ InputAgrees s z ∧ PositionBranch s z fresh ∧
    e = z.writeU64 0x200001ff8 (flagWord fresh) ∧
    InputAgrees s e ∧ Saved .stake s e (r 6) (r 7) (r 8) (r 9) ∧
    r 10 = 0x200002000 ∧ e.readU64 0x200001ff8 = flagWord fresh ∧ Finishes ⟨r,1264,[f],e⟩ after

theorem visit_position (r : Nat → UInt64) (ret : f.ret = 168) (ag : InputAgrees s e)
    (saved : Saved .stake s e (r 6) (r 7) (r 8) (r 9)) (sp : r 10 = 0x200002000)
    (ok : Finishes ⟨r,1254,[f],e⟩ after) : PositionAt s after := by
  obtain ⟨farm,pos,owner,amt,src,vault,mint,token,prog⟩ := saved
  let child : Frame := ⟨entry s 0,entry s 1,entry s 2,s.readU64 (dataPtr s+1),0x200002000,1262⟩
  let z := positionSpill s e
  obtain ⟨_,run⟩ := ok
  have h := runI_halts run
  iterate 8 (rw [halts_iff] at h; simp [*] at h)
  change Halts _ ⟨_,1161,[child,f],e⟩ _ at h
  iterate 5 (rw [halts_iff] at h; simp [*,store] at h)
  have h' : ∃ u, u 6 = entry s 1 ∧ u 7 = 0x200001ff8 ∧ u 8 = entry s 2 ∧
      u 9 = dataPtr s+dataLen s ∧ u 10 = 0x200003000 ∧
      Halts lean_farms.insns ⟨u,1166,[child,f],z⟩ (.exit 0 after) :=
    ⟨_,rfl,rfl,rfl,rfl,rfl,h⟩
  obtain ⟨u,p,d,user,program,stack,tail⟩ := h'
  have word : z.readU64 0x200002ff8 = entry s 0 := Kit.readU64_writeU64_same ..
  obtain ⟨fresh,fields,ready⟩ := position_branch u ret (show child.ret = 1262 from rfl) p d user program stack word tail
  obtain ⟨v,a,b,c,k,t,rest⟩ := return_flag (show child.ret = 1262 from rfl) ready
  let post := z.writeU64 0x200001ff8 (flagWord fresh)
  have zag : InputAgrees s z := input_spill ag _ _ (by decide)
  have away (addr : UInt64) (h1 : Far addr 8 0x200001ff8 8) (h2 : Far addr 8 0x200002ff8 8) :
      post.readU64 addr = e.readU64 addr := (r64_w64_far h1).trans (r64_w64_far h2)
  refine ⟨v,f,z,post,fresh,ret,zag,fields,rfl,input_spill zag _ _ (by decide),?_,t,Kit.readU64_writeU64_same ..,rest⟩
  refine ⟨a,b,c,k,?_,?_,?_,?_,?_⟩
  all_goals rw [away _ (by unfold Far; decide) (by unfold Far; decide)] <;> assumption

end FarmAudit.Guard.Staking
