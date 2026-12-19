import FarmAudit.StakeIdentities
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built Spec.Farm FarmSafety Parser
attribute [local simp] step Src.get alu64 jumpTaken load Spec.set

def PositionBranch (s e : SvmState) (fresh : Bool) : Prop :=
  let p := entry s 1
  let user := entry s 2
  let pid := dataPtr s+dataLen s
  if fresh then LeanFarms.PosAccountOk e p pid ∧ e.readU64 (p+88) = 0 ∧
    e.readU8 (p+1) ≠ 0 ∧ e.readU8 (user+1) ≠ 0
  else LeanFarms.PosOk e p (entry s 0) user pid

private theorem ownerCall : KeyCallAt lean_farms.insns 1174 209 := by simp [KeyCallAt,KeyFnAt]

def FlagReady (e after : SvmState) (g f : Frame) (fresh : Bool) : Prop :=
  ∃ u, u 7 = 0x200001ff8 ∧
    Halts lean_farms.insns ⟨u,if fresh then 1204 else 1191,[g,f],e⟩ (.exit 0 after)

private theorem from_magic (v : Nat → UInt64) (ret : f.ret = 168) (back : g.ret = 1262)
    (six : v 6 = entry s 1) (seven : v 7 = 0x200001ff8) (eight : v 8 = entry s 2)
    (nine : v 9 = dataPtr s+dataLen s) (ten : v 10 = 0x200003000)
    (farm : e.readU64 0x200002ff8 = entry s 0)
    (header : LeanFarms.PosAccountOk e (entry s 1) (dataPtr s+dataLen s))
    (hv : Halts lean_farms.insns ⟨v,1182,[g,f],e⟩ (.exit 0 after)) :
    ∃ fresh, PositionBranch s e fresh ∧ FlagReady e after g f fresh := by
  by_cases z : e.readU64 (entry s 1+88) = 0
  · by_cases signer : e.readU8 (entry s 1+1) = 0
    · repeat (rw [halts_iff] at hv; simp [*] at hv)
    by_cases auth : e.readU8 (entry s 2+1) = 0
    · repeat (rw [halts_iff] at hv; simp [*] at hv)
    iterate 6 (rw [halts_iff] at hv; simp [*] at hv)
    refine ⟨true,⟨header,z,signer,auth⟩,_,?_,hv⟩
    exact seven
  · have zero : ZeroReturn 1189 [g,f] e after := by
      intro v' hh
      apply Classical.byContradiction; intro nz
      repeat (rw [halts_iff] at hh; simp [*] at hh)
    iterate 7 (rw [halts_iff] at hv; simp [*] at hv)
    obtain ⟨ok,u,keep,rz,tail⟩ := position_guard _ (by change 4 < 64; decide) zero hv
    have dest : u 7 = 0x200001ff8 := keep.seven
    iterate 2 (rw [halts_iff] at tail; simp [*] at tail)
    refine ⟨false,ok,_,?_,tail⟩
    exact dest

theorem position_branch (r : Nat → UInt64) (ret : f.ret = 168) (back : g.ret = 1262)
    (p : r 6 = entry s 1) (outp : r 7 = 0x200001ff8) (user : r 8 = entry s 2)
    (pid : r 9 = dataPtr s+dataLen s) (sp : r 10 = 0x200003000)
    (farm : e.readU64 0x200002ff8 = entry s 0)
    (h : Halts lean_farms.insns ⟨r,1166,[g,f],e⟩ (.exit 0 after)) :
    ∃ fresh, PositionBranch s e fresh ∧ FlagReady e after g f fresh := by
  by_cases w : e.readU8 (entry s 1+2) = 0
  · repeat (rw [halts_iff] at h; simp [*] at h)
  iterate 5 (rw [halts_iff] at h; simp [*] at h)
  obtain ⟨v,rc,six,seven,eight,nine,ten,hv⟩ := keyfn_call ownerCall _ _ _ (by change 3 < 64; decide) h
  simp [*] at rc six seven eight nine ten
  by_cases k : keyEqB e (entry s 1+40) (dataPtr s+dataLen s) = true
  case neg =>
    simp [*] at rc
    repeat (rw [halts_iff] at hv; simp [*] at hv)
  simp [*] at rc
  by_cases size : e.readU64 (entry s 1+80) = 104
  case neg => repeat (rw [halts_iff] at hv; simp [*] at hv)
  iterate 4 (rw [halts_iff] at hv; simp [*] at hv)
  exact from_magic (Spec.set (Spec.set v 1 1) 1 104) ret back six seven eight nine ten farm ⟨w,keys_of_flag k,size⟩ hv

end FarmAudit.Guard.Staking
