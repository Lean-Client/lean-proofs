import FarmAudit.OpenVaultAccounts
namespace FarmAudit.Guard.Opening.Origin
open LeanSVM Spec Spec.Built Spec.Farm FarmSafety Parser
attribute [local simp] step Src.get alu64 jumpTaken load Spec.set

-- Replay the three private prechecks of cascade 15 with the environment fixed in OpenAt.
private theorem at_key : KeyCallAt lean_farms.insns 1789 209 := by simp [KeyCallAt,KeyFnAt]

private theorem funding (ret : f.ret = 191) (cur : OpenAt s e after f 1773) :
    e.readU8 (entry s 1+1) ≠ 0 ∧ 165 ≤ e.readU64 (entry s 2+80) ∧ OpenAt s e after f 1785 := by
  obtain ⟨r,saved,sp,h⟩ := cur
  obtain ⟨farm,rv,sv,funder,source,mint,auth,token,data_⟩ := saved
  by_cases no : e.readU8 (entry s 1+1) = 0
  · repeat (rw [halts_iff] at h; simp [*] at h)
  by_cases size : 165 ≤ e.readU64 (entry s 2+80)
  case neg => repeat (rw [halts_iff] at h; simp [*] at h)
  iterate 6 (rw [halts_iff] at h; simp [*] at h)
  refine ⟨no,size,⟨_,?_,?_,h⟩⟩
  · exact ⟨farm,rv,sv,funder,source,mint,auth,token,data_⟩
  · exact sp

private theorem source_owner (ret : f.ret = 191) (cur : OpenAt s e after f 1785) :
    keyEqB e (entry s 1+8) (entry s 2+120) = true ∧ OpenAt s e after f 1794 := by
  obtain ⟨r,saved,sp,h⟩ := cur
  obtain ⟨farm,rv,sv,funder,source,mint,auth,token,data_⟩ := saved
  iterate 4 (rw [halts_iff] at h; simp [*] at h)
  obtain ⟨u,rc,six,seven,eight,nine,ten,h⟩ := keyfn_call at_key _ _ _ (by change 2 < 64; decide) h
  simp [*] at rc six seven eight nine ten
  by_cases key : keyEqB e (entry s 1+8) (entry s 2+120) = true
  case neg =>
    simp [*] at rc
    repeat (rw [halts_iff] at h; simp [*] at h)
  simp [*] at rc
  iterate 2 (rw [halts_iff] at h; simp [*] at h)
  refine ⟨key,⟨_,?_,?_,h⟩⟩
  · exact ⟨six,nine,eight,funder,source,mint,auth,token,data_⟩
  · exact ten

private theorem token_identity (ret : f.ret = 191) (cur : OpenAt s e after f 1794) :
    e.readU8 (entry s 5+1) = 0 ∧ TokenOK e (entry s 6) (entry s 4) ∧ OpenAt s e after f 1801 := by
  obtain ⟨r,saved,sp,h⟩ := cur
  obtain ⟨farm,rv,sv,funder,source,mint,auth,token,data_⟩ := saved
  have zToken : ZeroReturn 1800 [f] e after := by
    intro u hh
    apply Classical.byContradiction; intro nz
    repeat (rw [halts_iff] at hh; simp [*] at hh)
  by_cases external : e.readU8 (entry s 5+1) = 0
  case neg => repeat (rw [halts_iff] at h; simp [*] at h)
  iterate 6 (rw [halts_iff] at h; simp [*] at h)
  obtain ⟨tok,v,vk,vz,hv⟩ := token_guard _ (by change 3 < 64; decide) zToken h
  have vsix : v 6 = entry s 0 := vk.six
  have veight : v 8 = entry s 7 := vk.eight
  have vnine : v 9 = entry s 3 := vk.nine
  have vsp : v 10 = 0x200002000 := vk.sp
  rw [halts_iff] at hv; simp [*] at hv
  exact ⟨external,tok,⟨v,⟨vsix,vnine,veight,funder,source,mint,auth,token,data_⟩,vsp,hv⟩⟩

theorem funder_at (ret : f.ret = 191) (cur : OpenAt s e after f 1773) :
    FunderWire s e ∧ OpenAt s e after f 1801 := by
  obtain ⟨sign,size,q⟩ := funding ret cur
  obtain ⟨owner,q⟩ := source_owner ret q
  obtain ⟨auth,token,q⟩ := token_identity ret q
  exact ⟨⟨sign,size,owner,auth,token⟩,q⟩
end FarmAudit.Guard.Opening.Origin
