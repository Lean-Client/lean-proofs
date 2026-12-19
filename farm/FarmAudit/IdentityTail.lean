import FarmAudit.GuardOrigin
import FarmAudit.LoadedPosition
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser

def identityPC (op : FarmOp) := if op = .claim then 815 else 541

structure AtIdentity (op : FarmOp) (s e : SvmState) (r : Nat → UInt64) (f : Frame) : Prop where
  ret : f.ret = op.returnPC
  inputs : InputAgrees s e
  slot : e.slot = s.slot
  handler : e.cpiHandler = s.cpiHandler
  sp : r 10 = 0x200002000
  saved : Saved op s e (r 6) (r 7) (r 8) (r 9)

def IdentityTail (op : FarmOp) (s after : SvmState) : Prop :=
  ∃ r f e, AtIdentity op s e r f ∧ Finishes ⟨r,identityPC op,[f],e⟩ after

theorem advance_identity (select : op = .claim ∨ op = .exit) (hm : Machine s pid)
    (ld : Loads c s) (full : ∀ i < 8, Full s i) (len : dataLen s = op.length)
    (path : Run n (start lean_farms s) m) (abi : HandlerABI op s m) (ok : Finishes m after) :
    InputsCertified pid c s ∧ IdentityTail op s after := by
  obtain ⟨v,b,header,success,_,w,origin,env⟩ := advance_with_origin abi ok
  have initial := run_append path origin
  have slot : v.env.slot = s.slot := env ▸ Clock.run_keeps_slot initial
  have handler : v.env.cpiHandler = s.cpiHandler := env ▸ run_keeps_handler initial
  have hdr := loaded_guard hm ld (full 0 (by decide)) len b.inputs header
  have farm : IsFarm LeanFarms.adapter pid c (keyAt s (entry s 0)) := by
    rcases select with rfl | rfl <;> exact hdr.2
  obtain ⟨f,frames,ret⟩ : ∃ f, v.frames = [f] ∧ f.ret = op.returnPC := by
    have st := b.frames
    cases eq : v.frames with
    | nil => rw [eq] at st; contradiction
    | cons f fs =>
      rw [eq] at st
      obtain ⟨rt,empty⟩ := List.cons.inj st
      exact ⟨f,by rw [List.map_eq_nil_iff.mp empty],rt⟩
  rcases select with rfl | rfl
  · obtain ⟨_,_,r,saved,sp,tail⟩ := vault_claim b success
    rw [frames] at tail
    obtain ⟨_,run⟩ := tail
    obtain ⟨tok,pos,u,keep,usp,rest⟩ := claim_checks _ ret sp saved (runI_halts run)
    exact ⟨load_position_inputs hm ld full len farm b.inputs tok pos,u,f,v.env,
      ⟨ret,b.inputs,slot,handler,usp,keep⟩,halts_run rest⟩
  · obtain ⟨_,_,r,saved,sp,tail⟩ := vault_exit b success
    rw [frames] at tail
    obtain ⟨_,run⟩ := tail
    obtain ⟨tok,pos,u,keep,usp,rest⟩ := exit_checks _ ret sp saved (runI_halts run)
    exact ⟨load_position_inputs hm ld full len farm b.inputs tok pos,u,f,v.env,
      ⟨ret,b.inputs,slot,handler,usp,keep⟩,halts_run rest⟩

theorem signed_position_from_entry (hm : Machine s pid) (ld : Loads c s)
    (tag : s.mem (dataPtr s) = 2 ∨ s.mem (dataPtr s) = 3) (ok : (ofBuild lean_farms).run s after) :
    InputsCertified pid c s := by
  obtain ⟨full,op,wire,len,_,_,path,abi,tail⟩ := classify_success s hm.laid ok
  have select : op = .claim ∨ op = .exit := by
    rw [wire] at tag; cases op <;> simp_all [FarmOp.tag]
  exact (advance_identity select hm ld full len path abi tail).1
end FarmAudit.Guard
