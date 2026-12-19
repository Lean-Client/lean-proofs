import FarmAudit.ElfExitStep
namespace FarmAudit.Guard.Opening
open LeanSVM Spec Spec.Built Spec.Farm FarmSafety Parser
attribute [local simp] step Src.get alu64 jumpTaken load Spec.set

private theorem at_key : KeyCallAt lean_farms.insns 1789 209 := by simp [KeyCallAt,KeyFnAt]

structure FunderWire (s e : SvmState) : Prop where
  funder : e.readU8 (entry s 1+1) ≠ 0
  size : 165 ≤ e.readU64 (entry s 2+80)
  owner : keyEqB e (entry s 1+8) (entry s 2+120) = true
  authority : e.readU8 (entry s 5+1) = 0
  token : TokenOK e (entry s 6) (entry s 4)

def AfterFunder (s after : SvmState) : Prop :=
  ∃ r f e, f.ret = 191 ∧ InputAgrees s e ∧ FunderWire s e ∧
    Saved .openFarm s e (r 6) (r 7) (r 8) (r 9) ∧ r 10 = 0x200002000 ∧
    Finishes ⟨r,1801,[f],e⟩ after

private structure Cursor (s e after : SvmState) (f : Frame) (pc : Nat) : Prop where
  state : ∃ r, Saved .openFarm s e (r 6) (r 7) (r 8) (r 9) ∧ r 10 = 0x200002000 ∧
    Halts lean_farms.insns ⟨r,pc,[f],e⟩ (.exit 0 after)

private theorem funding (ret : f.ret = 191) (cur : Cursor s e after f 1773) :
    e.readU8 (entry s 1+1) ≠ 0 ∧ 165 ≤ e.readU64 (entry s 2+80) ∧ Cursor s e after f 1785 := by
  obtain ⟨r,saved,sp,h⟩ := cur.state
  obtain ⟨farm,rv,sv,funder,source,mint,auth,token,data_⟩ := saved
  by_cases no : e.readU8 (entry s 1+1) = 0
  · repeat (rw [halts_iff] at h; simp [*] at h)
  by_cases size : 165 ≤ e.readU64 (entry s 2+80)
  case neg => repeat (rw [halts_iff] at h; simp [*] at h)
  iterate 6 (rw [halts_iff] at h; simp [*] at h)
  refine ⟨no,size,⟨_,?_,?_,h⟩⟩
  · exact ⟨farm,rv,sv,funder,source,mint,auth,token,data_⟩
  · exact sp

private theorem source_owner (ret : f.ret = 191) (cur : Cursor s e after f 1785) :
    keyEqB e (entry s 1+8) (entry s 2+120) = true ∧ Cursor s e after f 1794 := by
  obtain ⟨r,saved,sp,h⟩ := cur.state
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

private theorem token_identity (ret : f.ret = 191) (cur : Cursor s e after f 1794) :
    e.readU8 (entry s 5+1) = 0 ∧ TokenOK e (entry s 6) (entry s 4) ∧ Cursor s e after f 1801 := by
  obtain ⟨r,saved,sp,h⟩ := cur.state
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

theorem open_funder (rem : Remainder .openFarm s after) : AfterFunder s after := by
  obtain ⟨r,f,e,ret,agree,sp,saved,_,run⟩ := rem
  have cur : Cursor s e after f 1773 := ⟨r,saved,sp,runI_halts run⟩
  obtain ⟨signed_,size,next⟩ := funding ret cur
  obtain ⟨owner,next⟩ := source_owner ret next
  obtain ⟨auth,token,next⟩ := token_identity ret next
  obtain ⟨v,keep,vsp,hv⟩ := next.state
  exact ⟨v,f,e,ret,agree,⟨signed_,size,owner,auth,token⟩,keep,vsp,halts_run hv⟩

end FarmAudit.Guard.Opening
