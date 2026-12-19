import FarmAudit.OpenEntryOrigin
namespace FarmAudit.Guard.Opening
open LeanSVM Spec Spec.Built FarmSafety Parser

structure BeforeSchedule (s after : SvmState) : Prop where
  reached : ∃ e f, f.ret = 191 ∧ InputAgrees s e ∧ e.slot = s.slot ∧ e.cpiHandler = s.cpiHandler ∧ OpenAt s e after f 1816

def CheckedOpen (pid : Key) (s : SvmState) (c : Chain) : Prop :=
  OldOrFresh .openFarm c s pid ∧ Funding s c ∧ VaultAccountsChecked s c

theorem from_handler (hm : Machine s pid) (ld : Loads c s) (full : ∀ i < 8, Full s i)
    (len : dataLen s = FarmOp.openFarm.length) (path : Run n (start lean_farms s) m)
    (abi : HandlerABI .openFarm s m) (ok : Finishes m after) :
    CheckedOpen pid s c ∧ BeforeSchedule s after := by
  obtain ⟨⟨r,pc,frames,e⟩,body,wire,done,_,w,origin,eq⟩ := advance_with_origin abi ok
  have originPath := run_append path origin
  change w.env = e at eq
  have slot : e.slot = s.slot := eq ▸ Clock.run_keeps_slot originPath
  have handler : e.cpiHandler = s.cpiHandler := eq ▸ run_keeps_handler originPath
  obtain ⟨atPC,stack,sp,saved,ag⟩ := body
  change pc = 1773 at atPC
  subst pc
  cases frames with
  | nil => contradiction
  | cons f fs =>
    change f.ret :: fs.map Frame.ret = [191] at stack
    obtain ⟨ret,empty⟩ := List.cons.inj stack
    obtain rfl := List.map_eq_nil_iff.mp empty
    obtain ⟨_,run⟩ := done
    obtain ⟨fund,cur⟩ := Origin.funder_at ret (show OpenAt s e after f 1773 from ⟨r,saved,sp,runI_halts run⟩)
    obtain ⟨pair,q⟩ := open_pair ret cur
    exact ⟨⟨loaded_guard hm ld (full 0 (by decide)) len ag wire,loaded_funding hm ld full ag fund,
      vault_accounts_checked hm ld full ag pair⟩,⟨e,f,ret,ag,slot,handler,q⟩⟩

theorem open_checked_from_entry (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 0)
    (ok : (ofBuild lean_farms).run s after) : CheckedOpen pid s c ∧ BeforeSchedule s after := by
  obtain ⟨full,op,wire,len,_,_,path,abi,tail⟩ := classify_success s hm.laid ok
  rw [tag] at wire
  cases op with
  | stake | claim | exit => contradiction
  | openFarm => exact from_handler hm ld full len path abi tail

end FarmAudit.Guard.Opening
