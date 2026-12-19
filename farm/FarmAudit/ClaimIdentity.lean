import FarmAudit.PositionGuard
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser
attribute [local simp] step Src.get alu64 jumpTaken load Spec.set

theorem claim_checks (r : Nat → UInt64) (ret : f.ret = 147) (sp : r 10 = 0x200002000)
    (saved : Saved .claim s e (r 6) (r 7) (r 8) (r 9))
    (h : Halts lean_farms.insns ⟨r,804,[f],e⟩ (.exit 0 after)) :
    TokenOK e (entry s 7) (entry s 5) ∧
    LeanFarms.PosOk e (entry s 1) (entry s 0) (entry s 2) (dataPtr s+dataLen s) ∧
    ∃ u, Saved .claim s e (u 6) (u 7) (u 8) (u 9) ∧ u 10 = 0x200002000 ∧
      Halts lean_farms.insns ⟨u,815,[f],e⟩ (.exit 0 after) := by
  obtain ⟨farm,pos,owner,dest,vault,mint,auth,token,prog⟩ := saved
  have zToken : ZeroReturn 807 [f] e after := by
    intro u hh
    apply Classical.byContradiction; intro nz
    iterate 3 (rw [halts_iff] at hh; simp [*] at hh)
  have zPos : ZeroReturn 813 [f] e after := by
    intro u hh
    apply Classical.byContradiction; intro nz
    iterate 5 (rw [halts_iff] at hh; simp [*] at hh)
  iterate 3 (rw [halts_iff] at h; simp [*] at h)
  obtain ⟨tok,v,vk,vz,hv⟩ := token_guard _ (by change 3 < 64; decide) zToken h
  have vsix : v 6 = entry s 0 := vk.six
  have vseven : v 7 = entry s 1 := vk.seven
  have veight : v 8 = r 8 := vk.eight
  have vnine : v 9 = r 9 := vk.nine
  have vsp : v 10 = 0x200002000 := vk.sp
  clear h vk
  iterate 6 (rw [halts_iff] at hv; simp [*] at hv)
  obtain ⟨position,u,uk,uz,tail⟩ := position_guard _ (by change 3 < 64; decide) zPos hv
  have six : u 6 = entry s 0 := uk.six
  have seven : u 7 = entry s 1 := uk.seven
  have eight : u 8 = r 8 := uk.eight
  have nine : u 9 = r 9 := uk.nine
  have usp : u 10 = 0x200002000 := uk.sp
  iterate 2 (rw [halts_iff] at tail; simp [*] at tail)
  exact ⟨tok,position,Spec.set u 1 0,⟨six,seven,owner,dest,vault,mint,auth,token,prog⟩,usp,tail⟩
end FarmAudit.Guard
