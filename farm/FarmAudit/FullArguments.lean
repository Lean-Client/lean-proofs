import FarmAudit.HandlerArgs
import FarmAudit.HandlerRun

namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

/-- The same reachable machine carries every argument, the saved return address,
    and a byte-for-byte view of the original input. -/
theorem start_with_arguments {s : SvmState} {pid p d : Key} {c : Chain}
    (call : ExitCall LeanFarms.adapter pid c s p d) (laid : InputLaidOut s) :
    ∃ n m, Run n (start lean_farms s) m ∧ m.pc = 502 ∧ m.frames.map Frame.ret = [126] ∧
      HandlerArgs s m ∧ InputAgrees s m.env := by
  obtain ⟨_,r,e,setup,first,agree,sv,cursor,num⟩ := setup_first_account call laid
  have enough : 7 < count s := (call.full 7 (by decide)).1
  obtain ⟨_,v,walk,ptr,h6,h8,sp⟩ := remaining_walk _ r [] e num (by decide)
  rw [cursor,skip_input agree laid 8 _ (by omega),show 8 + (count s - 8) = count s by omega] at ptr
  have rg : InRegion (entry s (count s)) := (laid.2 _ (Nat.le_refl _)).1
  have stack := sp.trans sv.sp
  have w : WalkSlots s e v := by
    refine ⟨ptr,stack,?_,?_,?_,?_,?_,h8.trans sv.a4,h6.trans sv.a5,?_,?_⟩
    · rw [ptr]; exact (input_word agree rg 0 (by decide)).trans (by rw [UInt64.add_zero]; rfl)
    · rw [stack]; change e.readU64 0x200000fc0 + 8 = _; rw [sv.base]; rfl
    all_goals rw [stack]
    · exact sv.a1
    · exact sv.a2
    · exact sv.a3
    · exact sv.a6
    · exact sv.a7
  obtain ⟨b,checks,len,b6,b8,b9,b10⟩ := marker_regs call v [] e w
    (fun i hi => agree _ ((laid.2 i (by change i ≤ count s; omega)).1.1))
  have sv' : SavedAccounts s e b := ⟨b10.trans stack,sv.base,sv.a1,sv.a2,sv.a3,
    b8.trans (h8.trans sv.a4),b6.trans (h6.trans sv.a5),sv.a6,sv.a7⟩
  have region : 0x400000000 ≤ (dataPtr s).toNat := by
    obtain ⟨lo,hi⟩ := rg
    unfold dataPtr
    rw [UInt64.toNat_add]
    change 0x400000000 ≤ ((entry s (count s)).toNat + 8) % (2^64)
    omega
  obtain ⟨u,t,toPack,inputs,mem⟩ := from_tag_to_pack call b sv' first (b9.trans ptr) len agree region
  obtain ⟨m,toHandler,pc,frames,args,preserved⟩ := pack_handler inputs mem
  exact ⟨_,m,run_append (run_append (run_append (run_append setup walk) checks) toPack) toHandler,
    pc,frames,args,preserved⟩

end FarmAudit
