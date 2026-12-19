import FarmAudit.HandlerOpen
import FarmAudit.HandlerStake
import FarmAudit.HandlerClaim
namespace FarmAudit.Parser
open LeanSVM Spec Spec.Built FarmSafety

theorem at_handler (op : FarmOp) (abi : PackInputs s e r) (agree : InputAgrees s e)
    (cursor : r 9 = entry s (count s)) (ix : e.readU64 0x200000fc8 = dataPtr s) (laid : InputLaidOut s) :
    ∃ n m, Run n ⟨r,op.body,[],e⟩ m ∧ HandlerABI op s m := by
  cases op with
  | openFarm => exact ⟨_,pack_openFarm abi agree ix⟩
  | stake => exact ⟨_,pack_stake abi agree cursor laid⟩
  | claim => exact ⟨_,pack_claim abi agree⟩
  | exit =>
    obtain ⟨m,path,pc,frames,a,mem⟩ := pack_handler abi agree
    exact ⟨_,m,path,⟨pc,frames,a.farm,a.pos,a.owner,a.dest,a.blockPtr,a.sp,
      ⟨a.vault,a.mint,a.auth,a.token,a.pid⟩,mem⟩⟩

/-- Every successful run from the entry point has a supported ABI, including the data length
and each register/stack argument for the handler it actually enters. -/
theorem classify_success (s : SvmState) (laid : InputLaidOut s) (run : (ofBuild lean_farms).run s after) :
    (∀ i < 8, Full s i) ∧ ∃ op : FarmOp, s.mem (dataPtr s) = op.tag ∧ dataLen s = op.length ∧
      ∃ n m, Run n (start lean_farms s) m ∧ HandlerABI op s m ∧ Finishes m after := by
  obtain ⟨full,op,tag,len,n,r,t,route,abi,cur,ix,mem,_⟩ := success_dispatch s laid run
  obtain ⟨k,m,tail,args⟩ := at_handler op abi mem cur ix laid
  have reached := run_append route tail
  exact ⟨full,op,tag,len,_,m,reached,args,finish_tail reached run⟩

/-- A separate state-preservation obligation for each handler. The Exit case ranges only
over successful calls outside the standard ExitCall precondition. -/
def PreservesAt (op : FarmOp) : Prop :=
  ∀ {pid c c' s after m}, LeanFarms.Inv pid c → Machine s pid → (ofBuild lean_farms).on s →
    Loads c s → Stores c s after c' → Lamports c s after c' →
    (∀ i < 8, Full s i) → s.mem (dataPtr s) = op.tag → dataLen s = op.length →
    (∃ n, Run n (start lean_farms s) m) → HandlerABI op s m → Finishes m after →
    (op = .exit → ∀ p d, ¬ ExitCall LeanFarms.adapter pid c s p d) → LeanFarms.Inv pid c'

theorem p4_of_handler_preservation (ho : PreservesAt .openFarm) (hs : PreservesAt .stake)
    (hc : PreservesAt .claim) (he : PreservesAt .exit) : P4 (ofBuild lean_farms) LeanFarms.adapter := by
  apply p4_of_other_steps
  intro pid c c' s after inv machine on loads run stores balances other
  obtain ⟨full,op,tag,len,n,m,path,abi,done⟩ := classify_success s machine.laid run
  have applyOp : PreservesAt op := by cases op <;> assumption
  exact applyOp inv machine on loads stores balances full tag len ⟨n,path⟩ abi done (fun _ => other)
end FarmAudit.Parser
