import FarmAudit.GuardedDispatch
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built Spec.Farm FarmSafety Parser
attribute [local simp] step Src.get alu64 jumpTaken load Spec.set

private theorem at_key : KeyCallAt lean_farms.insns 524 209 := by simp [KeyCallAt, KeyFnAt]

theorem vault_exit (b : Body .exit s m) (ok : Finishes m after) :
    keyEqB m.env (entry s 4+8) (entry s 0+104) = true ∧
    165 ≤ m.env.readU64 (entry s 3+80) ∧
    ∃ u, Saved .exit s m.env (u 6) (u 7) (u 8) (u 9) ∧ u 10 = 0x200002000 ∧
      Finishes ⟨u,530,m.frames,m.env⟩ after := by
  obtain ⟨r,k,frames,e⟩ := m
  obtain ⟨atPC,stack,sp,saved,_⟩ := b
  change k = 520 at atPC
  change r 10 = 0x200002000 at sp
  change Saved .exit s e (r 6) (r 7) (r 8) (r 9) at saved
  obtain ⟨farm,pos,prog,mint,owner,dest,vault,auth,token⟩ := saved
  subst k
  cases frames with
  | nil => contradiction
  | cons f fs =>
    change f.ret :: fs.map Frame.ret = [126] at stack
    obtain ⟨ret,empty⟩ := List.cons.inj stack
    obtain rfl := List.map_eq_nil_iff.mp empty
    obtain ⟨_,run⟩ := ok
    have h := runI_halts run
    iterate 4 (rw [halts_iff] at h; simp [*] at h)
    obtain ⟨u,rc,six,seven,eight,nine,ten,h⟩ := keyfn_call at_key _ _ _ (by change 2 < 64; decide) h
    simp [*] at rc six seven eight nine ten
    by_cases key : keyEqB e (entry s 4+8) (entry s 0+104) = true
    · simp [*] at rc
      by_cases short : e.readU64 (entry s 3+80) < 165
      · iterate 8 (rw [halts_iff] at h; simp [*] at h)
      · iterate 5 (rw [halts_iff] at h; simp [*] at h)
        refine ⟨key,(by change 165 ≤ e.readU64 (entry s 3+80); apply UInt64.le_iff_toNat_le.mpr; rw [UInt64.lt_iff_toNat_lt] at short; omega),_,?_,?_,halts_run h⟩
        · exact ⟨six,seven,eight,nine,owner,dest,vault,auth,token⟩
        · exact ten
    · simp [*] at rc
      iterate 5 (rw [halts_iff] at h; simp [*] at h)
end FarmAudit.Guard
