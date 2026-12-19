import FarmAudit.ExitCpiResult
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

private theorem copy_keeps (dst src len : UInt64) (n : Nat) (e : SvmState) :
    (sysMemcpy.loop dst src len n e).cpiHandler = e.cpiHandler := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih => exact ih _

private theorem fill_keeps (dst val len : UInt64) (n : Nat) (e : SvmState) :
    (sysMemset.loop dst val len n e).cpiHandler = e.cpiHandler := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih => exact ih _

private theorem bytes_keep (bs : List UInt8) (e : SvmState) (p : UInt64) :
    (e.writeBytes p bs).cpiHandler = e.cpiHandler := by
  induction bs generalizing e p with
  | nil => rfl
  | cons _ _ ih => exact ih _ _

private def unpack : SvmStep UInt64 → Option (UInt64 × SvmState)
  | .ok v t => some (v,t)
  | .err _ _ => none

private theorem unpack_ok (act : SvmStep UInt64) (h : unpack act = some (rc,t)) : act = .ok rc t := by
  cases act with
  | ok => cases h; rfl
  | err => contradiction

private theorem syscall_keeps (h : UInt64) (r : Nat → UInt64) (s t : SvmState) (rc : UInt64)
    (ok : syscall h r s = some (rc,t)) : t.cpiHandler = s.cpiHandler := by
  unfold syscall at ok
  repeat' split at ok
  all_goals first | contradiction | (cases ok; rfl) | skip
  all_goals first
    | (rename_i eq; unfold sysMemcpy at eq; cases eq; cases ok; exact copy_keeps ..)
    | (rename_i eq; unfold sysMemset at eq; cases eq; cases ok; exact fill_keeps ..)
    | (rename_i eq; unfold sysMemcmp at eq; cases eq; cases ok; rfl)
    | (have eq := unpack_ok (sysSha256 (r 1) (r 2) (r 3) s) ok
       unfold sysSha256 at eq; split at eq <;> cases eq <;> first | rfl | exact bytes_keep ..)
    | (have eq := unpack_ok (sysGetClock (r 1) s) ok
       unfold sysGetClock at eq; split at eq <;> cases eq <;> rfl)
    | (have eq := unpack_ok (sysInvokeSignedC (r 1) (r 2) (r 3) (r 4) (r 5) s) ok
       unfold sysInvokeSignedC at eq; simp only at eq
       split at eq <;> (try split at eq) <;> cases eq <;> rfl)

theorem step_keeps_handler {code : Array Insn} {m v : Mach} (h : step code m = .running v) :
    v.env.cpiHandler = m.env.cpiHandler := by
  unfold step at h
  simp only at h
  split at h
  all_goals first | (cases h; rfl) | contradiction | skip
  all_goals try simp only at h
  all_goals repeat' (split at h <;> (try simp only at h))
  all_goals first | contradiction | (cases h; rfl) | skip
  all_goals first
    | (cases h; change (store _ _ _ _).cpiHandler = _; unfold store; (repeat' split) <;> rfl)
    | (rename_i eq; cases h; exact syscall_keeps _ _ _ _ _ eq)

theorem run_keeps_handler (path : Run n m v) : v.env.cpiHandler = m.env.cpiHandler := by
  induction path with
  | zero => rfl
  | snoc _ h ih => exact (step_keeps_handler h).trans ih

end FarmAudit
