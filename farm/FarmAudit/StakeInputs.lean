import FarmAudit.PosCheck
import LeanFarms.Invariant
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

theorem start_after_position (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) :
    ∃ n m, Run n (start lean_farms s) m ∧ m.pc = 539 ∧ m.reg 0 = 0 ∧ ExitReady s m := by
  obtain ⟨_,r,f,fs,e,path,stack,ret,localArgs,args,agree⟩ := start_to_check_pos machine loads call
  have depth := congrArg List.length stack
  change (fs.map Frame.ret).length = 1 at depth
  have room : (f::fs).length + 1 < 64 := by simp at depth; simp; omega
  obtain ⟨_,v,tail,zero,keep⟩ := pos_return r f fs e room
    (by rw [args.pos,args.farm,args.owner,args.program]; exact loaded_position machine loads call agree)
  refine ⟨_,_,run_append path tail,ret,zero,stack,agree,?_⟩
  change ExitLocals s e (v 6) (v 7) (v 8) (v 9) (v 10)
  rw [keep.six,keep.seven,keep.eight,keep.nine,keep.sp]; exact localArgs

/-- Instantiate the farm's aggregate bound with the singleton list of the exiting position. -/
theorem amount_le_total (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) (inv : LeanFarms.Inv pid c)
    (agree : InputAgrees s e) :
    e.readU64 (entry s 1 + 160) ≤ e.readU64 (entry s 0 + 224) := by
  have f0 : Full s 0 := call.full 0 (by decide)
  have f1 : Full s 1 := call.full 1 (by decide)
  have pos : keyAt s (entry s 1) = p := call.pos.1
  have farm : keyAt s (entry s 0) = farmOf LeanFarms.adapter c p := call.farm
  have pl : s.readU64 (entry s 1 + 80) = 104 :=
    (LeanFarms.ld_len loads f1).symm.trans (pos ▸ call.pos.2.2.1)
  have fl := (loaded_header call loads (e := s) (fun _ _ => rfl)).1
  have amt := LeanFarms.ld_u64 loads f1 72 (by rw [pl]; decide)
  have total := LeanFarms.ld_u64 loads f0 136 (by rw [fl]; decide)
  rw [pos,UInt64.add_assoc] at amt
  rw [farm,UInt64.add_assoc] at total
  have position : LeanFarms.IsPosRec pid c p := ⟨call.pos.2.1,call.pos.2.2.1,call.pos.2.2.2.1⟩
  have farmValid : IsFarm LeanFarms.adapter pid c (farmOf LeanFarms.adapter c p) := call.pos.2.2.2.2
  have singleton := (inv.farm (farmOf LeanFarms.adapter c p) farmValid).staked [p] (by simp)
    (fun q hq => by rw [List.mem_singleton.mp hq]; exact ⟨position,rfl⟩)
  have le : (c p).u64 72 ≤ (c (farmOf LeanFarms.adapter c p)).u64 136 := by
    apply UInt64.le_iff_toNat_le.mpr; simpa [LeanFarms.qAmt,LeanFarms.aTotal] using singleton
  have posRegion : InRegion (entry s 1) := (machine.laid.2 1 (Nat.le_of_lt f1.1)).1
  have farmRegion : InRegion (entry s 0) := (machine.laid.2 0 (Nat.zero_le _)).1
  rw [record_word agree posRegion 160 (by decide),record_word agree farmRegion 224 (by decide)]
  exact amt ▸ total ▸ le
end FarmAudit
