import FarmAudit.OpenVaultHelper
namespace FarmAudit.Guard.Opening
open LeanSVM Spec Spec.Built Spec.Farm FarmSafety Parser
attribute [local simp] step Src.get alu64 jumpTaken load Spec.set

def OpenAt (s e after : SvmState) (f : Frame) (pc : Nat) : Prop :=
  ∃ r, Saved .openFarm s e (r 6) (r 7) (r 8) (r 9) ∧ r 10 = 0x200002000 ∧
    Halts lean_farms.insns ⟨r,pc,[f],e⟩ (.exit 0 after)

private theorem stake_vault (ret : f.ret = 191) (cur : OpenAt s e after f 1801) :
    LeanFarms.VaultOk e (entry s 7) (entry s 5) ∧ OpenAt s e after f 1805 := by
  obtain ⟨r,saved,sp,h⟩ := cur
  obtain ⟨farm,rv,sv,funder,source,mint,auth,token,data_⟩ := saved
  have zero : ZeroReturn 1804 [f] e after := by
    intro v tail
    apply Classical.byContradiction; intro nz
    repeat (rw [halts_iff] at tail; simp [*] at tail)
  iterate 3 (rw [halts_iff] at h; simp [*] at h)
  obtain ⟨ok,v,keep,vz,tail⟩ := vault_helper _ (by change 3 < 64; decide) zero h
  have six : v 6 = entry s 0 := keep.six
  have eight : v 8 = entry s 7 := keep.eight
  have nine : v 9 = entry s 3 := keep.nine
  have ten : v 10 = 0x200002000 := keep.sp
  rw [halts_iff] at tail; simp [*] at tail
  exact ⟨ok,v,⟨six,nine,eight,funder,source,mint,auth,token,data_⟩,ten,tail⟩

private theorem reward_vault (ret : f.ret = 191) (cur : OpenAt s e after f 1805) :
    LeanFarms.VaultOk e (entry s 3) (entry s 5) ∧ OpenAt s e after f 1809 := by
  obtain ⟨r,saved,sp,h⟩ := cur
  obtain ⟨farm,rv,sv,funder,source,mint,auth,token,data_⟩ := saved
  have zero : ZeroReturn 1808 [f] e after := by
    intro v tail
    apply Classical.byContradiction; intro nz
    repeat (rw [halts_iff] at tail; simp [*] at tail)
  iterate 3 (rw [halts_iff] at h; simp [*] at h)
  obtain ⟨ok,v,keep,vz,tail⟩ := vault_helper _ (by change 3 < 64; decide) zero h
  have six : v 6 = entry s 0 := keep.six
  have eight : v 8 = entry s 7 := keep.eight
  have nine : v 9 = entry s 3 := keep.nine
  have ten : v 10 = 0x200002000 := keep.sp
  rw [halts_iff] at tail; simp [*] at tail
  exact ⟨ok,v,⟨six,nine,eight,funder,source,mint,auth,token,data_⟩,ten,tail⟩

private theorem cmp1813 : KeyCallAt lean_farms.insns 1813 209 := by simp [KeyCallAt,KeyFnAt]

private theorem distinct_keys (ret : f.ret = 191) (cur : OpenAt s e after f 1809) :
    keyEqB e (entry s 7+8) (entry s 3+8) = false ∧ OpenAt s e after f 1816 := by
  obtain ⟨r,saved,sp,h⟩ := cur
  obtain ⟨farm,rv,sv,funder,source,mint,auth,token,data_⟩ := saved
  iterate 4 (rw [halts_iff] at h; simp [*] at h)
  obtain ⟨v,rc,six,_,eight,nine,ten,h⟩ := keyfn_call cmp1813 _ _ _ (by change 2 < 64; decide) h
  simp [*] at rc six eight nine ten
  by_cases key : keyEqB e (entry s 7+8) (entry s 3+8) = true
  · simp [*] at rc
    repeat (rw [halts_iff] at h; simp [*] at h)
  · simp [*] at rc
    iterate 2 (rw [halts_iff] at h; simp [*] at h)
    refine ⟨by simpa using key,_,?_,?_,h⟩
    · exact ⟨six,nine,eight,funder,source,mint,auth,token,data_⟩
    · exact ten

structure VaultPair (s e : SvmState) : Prop where
  stake : LeanFarms.VaultOk e (entry s 7) (entry s 5)
  reward : LeanFarms.VaultOk e (entry s 3) (entry s 5)
  distinct : keyEqB e (entry s 7+8) (entry s 3+8) = false

theorem open_pair (ret : f.ret = 191) (cur : OpenAt s e after f 1801) :
    VaultPair s e ∧ OpenAt s e after f 1816 := by
  obtain ⟨a,c1⟩ := stake_vault ret cur
  obtain ⟨b,c2⟩ := reward_vault ret c1
  obtain ⟨ne,c3⟩ := distinct_keys ret c2
  exact ⟨⟨a,b,ne⟩,c3⟩

end FarmAudit.Guard.Opening
