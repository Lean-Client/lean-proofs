import FarmAudit.StakeEffectiveSlot

namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

structure WindowStart (pid : Key) (c : Chain) (s e : SvmState) (fresh : Bool) : Prop where
  inputs : InputAgrees s e
  runtime : Runtime s e
  position : PositionAccount pid s c fresh
  spills : e.readU64 0x200001f68 = entry s 3 ∧ e.readU64 0x200001f88 = entry s 4 ∧
    e.readU64 0x200001f80 = entry s 5 ∧ e.readU64 0x200001f78 = entry s 7

def WindowTail (pid : Key) (s after : SvmState) (c : Chain) : Prop :=
  ∃ e fresh r f, WindowStart pid c s e fresh ∧ f.ret = 168 ∧ WindowRegs s r ∧
    r 0 = effectiveSlot s ∧ r 5 = farmLast s ∧ r 2 = farmRate s ∧
    Finishes ⟨r,1292,[f],withWindow s e fresh⟩ after

theorem window_from_entry (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 1)
    (ok : (ofBuild lean_farms).run s after) : SourceAccounts s c ∧ WindowTail pid s after c := by
  obtain ⟨src,r,f,e,fresh,ret,ag,pos,saved,sp,flag,tail⟩ := stake_from_entry hm ld tag ok
  obtain ⟨farm,position,user,amt,source,vault,mint,token,_⟩ := saved
  have runtime := shared_runtime ok tail
  have full := (classify_success s hm.laid ok).1
  have rg : InRegion (entry s 5) := (hm.laid.2 _ (Nat.le_of_lt (full 5 (by decide)).1)).1
  obtain ⟨v,p,slot,w⟩ := read_clock r rg ag runtime ⟨farm,position,user,amt,sp⟩ flag mint (fs := [f])
  obtain ⟨u,q,w',slot',rate,ending⟩ := window_fields v w slot ag (fs := [f]) (fresh := fresh)
  obtain ⟨_,z,path,last,eff,prev,rate'⟩ := select_window u w' slot' rate ending (fs := [f]) (e := e) (fresh := fresh)
  exact ⟨src,e,fresh,z,f,⟨ag,runtime,pos,source,vault,mint,token⟩,ret,last,eff,prev,rate',
    finish_tail path (finish_tail q (finish_tail p tail))⟩

/-- Supply preservation only on Stake; the three other tagged cases already have concrete ELF proofs. -/
theorem p4_from_stake_entry (hs : ∀ {pid c c' s after}, Inv pid c → Machine s pid → (ofBuild lean_farms).on s →
    Loads c s → Stores c s after c' → Lamports c s after c' → s.mem (dataPtr s) = 1 →
    (ofBuild lean_farms).run s after → Inv pid c') : P4 (ofBuild lean_farms) adapter := by
  apply p4_of_other_steps
  intro pid c c' s after inv hm on ld ok st lam _
  obtain ⟨_,op,wire,_⟩ := classify_success s hm.laid ok
  cases op with
  | openFarm => exact inv_open inv (Opening.open_step_from_entry hm ld st wire ok)
  | claim => exact Pay.Invoke.elf_claim_preserves_inv hm ld wire ok st inv
  | exit => exact Exit.elf_exit_preserves_inv hm ld wire ok st inv
  | stake => exact hs inv hm on ld st lam wire ok

end FarmAudit.Guard.Staking
