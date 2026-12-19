import FarmAudit.StakeDatedBook
namespace FarmAudit.Guard.Staking
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

def DatedTail (pid : Key) (s after : SvmState) (c : Chain) : Prop :=
  ∃ e fresh f, ∃ k : Route, ∃ z, WindowStart pid c s e fresh ∧ f.ret = 168 ∧
    (k.last s).toNat = Pay.bookedSlot s ∧ limbValue (k.low s z) (k.high s) = sourceAccumulator s ∧
    PositionWork k s (k.memory s e fresh z) after fresh f (k.low s z) (k.high s)

theorem dated_from_entry (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 1)
    (ok : (ofBuild lean_farms).run s after) : SourceAccounts s c ∧ DatedTail pid s after c := by
  obtain ⟨src,e,fresh,r,f,start,ret,regs,eff,prev,rate,tail⟩ := window_from_entry hm ld tag ok
  obtain ⟨k,z,u,date,val,w,h⟩ := book_dated ret (split_emission r ret regs eff prev rate tail)
  have full := (classify_success s hm.laid ok).1
  have rg : InRegion (entry s 1) := (hm.laid.2 _ (Nat.le_of_lt (full 1 (by decide)).1)).1
  have fork := prepare_position k u w rg start.inputs h
  refine ⟨src,e,fresh,f,k,z,start,ret,date,val,?_⟩
  cases fresh
  · obtain ⟨v,g,back,frame,a,b,c,d,sp,_,run⟩ := fork
    have ag : InputAgrees s (prepared k s (k.memory s e false z) false) :=
      input_spill (booked_inputs k start.inputs) _ _ (by cases k <;> decide)
    obtain ⟨u,b',c',stake,ml,buf,mh,old,stack,rest⟩ := settle_load v rg ag a b c (runI_halts run)
    obtain ⟨bound,rest⟩ := high_mark_guard k ret back rest
    exact ⟨u,g,back,frame.1,frame.2.1,frame.2.2.1,frame.2.2.2.1,frame.2.2.2.2,b',c',stake,ml,buf.trans d,mh,old,stack.trans sp,mh ▸ c' ▸ bound,halts_run rest⟩
  · exact fork

end FarmAudit.Guard.Staking
