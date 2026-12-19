import FarmAudit.VaultClaimGuard
import FarmAudit.VaultExitGuard
import FarmAudit.VaultStakeGuard
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser

def field : FarmOp → UInt64 | .claim => 48 | _ => 16
def resumePC : FarmOp → Nat | .openFarm => 1773 | .claim => 804 | .stake => 1241 | .exit => 530

def VaultAccounts (op : FarmOp) (c : Chain) (s : SvmState) : Prop :=
  keyAt s (entry s 4) = (c (keyAt s (entry s 0))).key (field op) ∧
  165 ≤ (c (keyAt s (entry s 3))).len

private theorem vault_accounts (hm : Machine s pid) (loads : Loads c s) (full : ∀ i < 8, Full s i)
    (hdr : OldOrFresh op c s pid) (old : op ≠ .openFarm) (agree : InputAgrees s e)
    (key : keyEqB e (entry s 4+8) (entry s 0+(88+field op)) = true)
    (len : 165 ≤ e.readU64 (entry s 3+80)) : VaultAccounts op c s := by
  have copy (i : Nat) (hi : i < 8) (o : UInt64) (small : o.toNat ≤ 136) :
      Kit.bytesAt e.mem (entry s i+o) 32 = Kit.bytesAt s.mem (entry s i+o) 32 := by
    apply LeanFarms.bytesAt_eq_iff.mpr
    intro j hj
    apply agree
    obtain ⟨lo,cap⟩ : InRegion (entry s i) := (hm.laid.2 _ (Nat.le_of_lt (full i hi).1)).1
    rw [UInt64.toNat_add,UInt64.toNat_add,UInt64.toNat_ofNat']
    omega
  have f : IsFarm LeanFarms.adapter pid c (keyAt s (entry s 0)) := by
    have x := hdr.2
    simpa [old] using x
  have size := (LeanFarms.ld_len loads (full 0 (by decide))).symm.trans f.2.1
  have bound : (field op).toNat + 32 ≤ (s.readU64 (entry s 0+80)).toNat := by
    rw [size]; cases op <;> decide
  have eq : Kit.key e (entry s 4+8) = Kit.key e (entry s 0+(88+field op)) := by
    simpa only [keyEqB,Bool.and_eq_true,beq_iff_eq,Kit.key,Prod.mk.injEq,and_assoc] using key
  have bytes := LeanFarms.key_eq_iff.mp eq
  rw [copy 4 (by decide) 8 (by decide),copy 0 (by decide) _ (by cases op <;> decide)] at bytes
  have lhs := LeanFarms.ld_key loads (full 0 (by decide)) (field op) bound
  rw [UInt64.add_assoc] at lhs
  have reg : InRegion (entry s 3) := (hm.laid.2 _ (Nat.le_of_lt (full 3 (by decide)).1)).1
  rw [input_word agree reg 80 (by decide)] at len
  exact ⟨bytes.trans lhs.symm,by rwa [LeanFarms.ld_len loads (full 3 (by decide))]⟩

def Remainder (op : FarmOp) (s after : SvmState) : Prop :=
  ∃ (u : Nat → UInt64) (f : Frame) (e : SvmState), f.ret = op.returnPC ∧
    InputAgrees s e ∧ u 10 = 0x200002000 ∧ Saved op s e (u 6) (u 7) (u 8) (u 9) ∧
    Finishes ⟨u,resumePC op,[f],e⟩ after

theorem checked_accounts (hm : Machine s pid) (loads : Loads c s) (full : ∀ i < 8, Full s i)
    (len : dataLen s = op.length) (abi : HandlerABI op s m) (ok : Finishes m after) :
    OldOrFresh op c s pid ∧ (op ≠ .openFarm → VaultAccounts op c s) ∧ Remainder op s after := by
  obtain ⟨⟨r,pc,frames,e⟩,b,wire,remaining⟩ := advance_guard abi ok
  have hdr := loaded_guard hm loads (full 0 (by decide)) len b.inputs wire
  refine ⟨hdr,?_⟩
  obtain ⟨f,rfl,ret⟩ : ∃ f, frames = [f] ∧ f.ret = op.returnPC := by
    have stack := b.frames
    cases frames with
    | nil => contradiction
    | cons f fs =>
      obtain ⟨rt,empty⟩ := List.cons.inj stack
      exact ⟨f,by rw [List.map_eq_nil_iff.mp empty],rt⟩
  cases op with
  | openFarm =>
    have pcEq : pc = 1773 := b.pc
    subst pc
    exact ⟨fun h => (h rfl).elim,r,f,e,ret,b.inputs,b.sp,b.saved,remaining⟩
  | claim =>
    obtain ⟨key,len',u,saved,sp,rest⟩ := vault_claim b remaining
    have vac : VaultAccounts .claim c s :=
      vault_accounts (op := .claim) hm loads full hdr (by decide) b.inputs key len'
    exact ⟨fun _ => vac,u,f,e,ret,b.inputs,sp,saved,rest⟩
  | stake =>
    obtain ⟨key,len',u,saved,sp,rest⟩ := vault_stake b remaining
    have vac : VaultAccounts .stake c s :=
      vault_accounts (op := .stake) hm loads full hdr (by decide) b.inputs key len'
    exact ⟨fun _ => vac,u,f,e,ret,b.inputs,sp,saved,rest⟩
  | exit =>
    obtain ⟨key,len',u,saved,sp,rest⟩ := vault_exit b remaining
    have vac : VaultAccounts .exit c s :=
      vault_accounts (op := .exit) hm loads full hdr (by decide) b.inputs key len'
    exact ⟨fun _ => vac,u,f,e,ret,b.inputs,sp,saved,rest⟩

/-- Obligations start after the ELF has checked account identities and lengths. -/
def PreservesBody (op : FarmOp) : Prop :=
  ∀ {pid c c' s after}, LeanFarms.Inv pid c → Machine s pid → (ofBuild lean_farms).on s →
    Loads c s → Stores c s after c' → Lamports c s after c' → (∀ i < 8, Full s i) →
    s.mem (dataPtr s) = op.tag → dataLen s = op.length → OldOrFresh op c s pid →
    (op ≠ .openFarm → VaultAccounts op c s) → Remainder op s after →
    (op = .exit → ∀ p d, ¬ ExitCall LeanFarms.adapter pid c s p d) → LeanFarms.Inv pid c'

theorem p4_of_checked_bodies (bodies : ∀ op, PreservesBody op) :
    P4 (ofBuild lean_farms) LeanFarms.adapter := by
  have branch (op : FarmOp) : PreservesAt op := by
    intro pid c c' s after m inv hm image ld st lam full tag len _ abi ok other
    obtain ⟨hdr,vault,remaining⟩ := checked_accounts hm ld full len abi ok
    exact bodies op inv hm image ld st lam full tag len hdr vault remaining other
  exact p4_of_handler_preservation (branch _) (branch _) (branch _) (branch _)
end FarmAudit.Guard
