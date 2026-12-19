import FarmAudit.EntryClaim
import FarmAudit.EntryOpenFarm
import FarmAudit.EntryExit
import FarmAudit.EntryStake
import FarmAudit.LoadedFarmHeader
import FarmAudit.ExistingHeader
namespace FarmAudit.Guard
open LeanSVM Spec Spec.Built FarmSafety Parser

structure Body (op : FarmOp) (s : SvmState) (m : Mach) : Prop where
  pc : m.pc = afterCheck op
  frames : m.frames.map Frame.ret = [op.returnPC]
  sp : m.reg 10 = 0x200002000
  saved : Saved op s m.env (m.reg 6) (m.reg 7) (m.reg 8) (m.reg 9)
  inputs : InputAgrees s m.env

theorem advance_guard (abi : HandlerABI op s m) (ok : Finishes m after) :
    ∃ v, Body op s v ∧ WireHeader op v.env (entry s 0) (dataPtr s+dataLen s) ∧ Finishes v after := by
  have pre : ∃ n v, Run n m v ∧ Before op s v := by
    cases op with
    | openFarm => exact ⟨_, enter_openFarm abi⟩
    | stake => exact ⟨_, enter_stake abi⟩
    | claim => exact ⟨_, enter_claim abi⟩
    | exit => exact ⟨_, enter_exit abi⟩
  obtain ⟨_,⟨r,pc,fs,e⟩,trace,atPC,frames,farm,program,sp,saved,inputs⟩ := pre
  obtain ⟨fuel,rest⟩ := finish_tail trace ok
  have h := runI_halts rest
  change pc = beforeCheck op at atPC
  subst pc
  obtain ⟨f,rfl,ret⟩ : ∃ f, fs = [f] ∧ f.ret = op.returnPC := by
    cases fs with
    | nil => contradiction
    | cons f tail =>
      change f.ret :: tail.map Frame.ret = [_] at frames
      obtain ⟨ret,empty⟩ := List.cons.inj frames
      exact ⟨f,by rw [List.map_eq_nil_iff.mp empty],ret⟩
  have savedFarm : r 6 = entry s 0 := saved.1
  have next : WireHeader op e (entry s 0) (dataPtr s+dataLen s) ∧
      ∃ u, u 6 = r 6 ∧ u 7 = r 7 ∧ u 8 = r 8 ∧ u 9 = r 9 ∧ u 10 = r 10 ∧
        Halts lean_farms.insns ⟨u,afterCheck op,[f],e⟩ (.exit 0 after) := by
    by_cases fresh : op = .openFarm
    · subst op
      obtain ⟨hdr,t⟩ := open_guard ret h
      rw [savedFarm,show r 2 = _ from program] at hdr
      exact ⟨hdr,t⟩
    · obtain ⟨hdr,t⟩ := existing_guard fresh ret h
      rw [show r 1 = _ from farm fresh,show r 2 = _ from program] at hdr
      exact ⟨by simpa [WireHeader,fresh] using hdr,t⟩
  obtain ⟨hdr,u,six,seven,eight,nine,ten,tail⟩ := next
  exact ⟨⟨u,afterCheck op,[f],e⟩,⟨rfl,by simp [ret],ten.trans sp,by
    change Saved op s e (u 6) (u 7) (u 8) (u 9)
    rwa [six,seven,eight,nine],inputs⟩,hdr,halts_run tail⟩

/-- Successful dispatch, including the actual pre-state of the chain's farm account. -/
theorem accepted_farm (machine : Machine s pid) (loads : Loads c s)
    (ok : (ofBuild lean_farms).run s after) :
    (∀ i < 8, Full s i) ∧ ∃ op : FarmOp, s.mem (dataPtr s) = op.tag ∧ dataLen s = op.length ∧
      OldOrFresh op c s pid ∧ ∃ v, Body op s v ∧ Finishes v after := by
  obtain ⟨full,op,tag,len,_,_,_,abi,tail⟩ := classify_success s machine.laid ok
  obtain ⟨v,body,wire,rest⟩ := advance_guard abi tail
  exact ⟨full,op,tag,len,loaded_guard machine loads (full 0 (by decide)) len body.inputs wire,v,body,rest⟩
end FarmAudit.Guard
