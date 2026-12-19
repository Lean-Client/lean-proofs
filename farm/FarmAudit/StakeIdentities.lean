import FarmAudit.OpenStepFromSettlement

namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built Spec.Farm FarmSafety Parser
attribute [local simp] step Src.get alu64 jumpTaken load Spec.set

private theorem ownerCall : KeyCallAt lean_farms.insns 1245 209 := by simp [KeyCallAt,KeyFnAt]

def At (pc : Nat) (s after : SvmState) : Prop :=
  ∃ r f e, f.ret = 168 ∧ InputAgrees s e ∧ Saved .stake s e (r 6) (r 7) (r 8) (r 9) ∧
    r 10 = 0x200002000 ∧ Finishes ⟨r,pc,[f],e⟩ after

theorem identities (rem : Remainder .stake s after) :
    ∃ r f e, f.ret = 168 ∧ InputAgrees s e ∧
      Kit.key e (entry s 2+8) = Kit.key e (entry s 3+120) ∧ TokenOK e (entry s 7) (entry s 5) ∧
      Saved .stake s e (r 6) (r 7) (r 8) (r 9) ∧ r 10 = 0x200002000 ∧ Finishes ⟨r,1254,[f],e⟩ after := by
  obtain ⟨r,f,e,ret,ag,sp,saved,_,run⟩ := rem
  change f.ret = 168 at ret
  have h := runI_halts run
  change Halts _ ⟨r,1241,[f],e⟩ _ at h
  obtain ⟨farm,pos,owner,amt,src,vault,mint,token,prog⟩ := saved
  iterate 4 (rw [halts_iff] at h; simp [*] at h)
  obtain ⟨u,rc,six,seven,eight,nine,ten,hu⟩ := keyfn_call ownerCall _ _ _ (by change 2 < 64; decide) h
  simp [*] at rc six seven eight nine ten
  by_cases key : keyEqB e (entry s 2+8) (entry s 3+120) = true
  case neg =>
    simp [*] at rc
    repeat (rw [halts_iff] at hu; simp [*] at hu)
  simp [*] at rc
  have zero : ZeroReturn 1253 [f] e after := by
    intro v hv
    apply Classical.byContradiction; intro nz
    iterate 3 (rw [halts_iff] at hv; simp [*] at hv)
  iterate 5 (rw [halts_iff] at hu; simp [*] at hu)
  obtain ⟨tok,v,keep,vz,hv⟩ := token_guard _ (by change 3 < 64; decide) zero hu
  have a : v 6 = entry s 0 := keep.six
  have b : v 7 = entry s 1 := keep.seven
  have c : v 8 = entry s 2 := keep.eight
  have d : v 9 = s.readU64 (dataPtr s+1) := keep.nine
  have stack : v 10 = 0x200002000 := keep.sp
  rw [halts_iff] at hv; simp [*] at hv
  exact ⟨v,f,e,ret,ag,keys_of_flag key,tok,⟨a,b,c,d,src,vault,mint,token,prog⟩,stack,halts_run hv⟩

end FarmAudit.Guard.Staking
