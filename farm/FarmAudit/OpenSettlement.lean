import FarmAudit.OpenReturnEvidence
namespace FarmAudit.Guard.Opening
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

def StoredRecord (s : SvmState) (acc : Account) : Prop :=
  acc.u64 0 = 0x3130304d5241464c ∧
  acc.u64 8 = bump s ∧
  acc.u64 16 = keyWord s 7 8 ∧
  acc.u64 24 = keyWord s 7 16 ∧
  acc.u64 32 = keyWord s 7 24 ∧
  acc.u64 40 = keyWord s 7 32 ∧
  acc.u64 48 = keyWord s 3 8 ∧
  acc.u64 56 = keyWord s 3 16 ∧
  acc.u64 64 = keyWord s 3 24 ∧
  acc.u64 72 = keyWord s 3 32 ∧
  acc.u64 80 = rate s ∧
  acc.u64 88 = begins s ∧
  acc.u64 96 = ends s ∧
  acc.u64 104 = 0 ∧
  acc.u64 112 = begins s ∧
  acc.u64 120 = 0 ∧
  acc.u64 128 = 0 ∧
  acc.u64 136 = 0 ∧
  acc.u64 144 = 0

structure Settlement (pid : Key) (s : SvmState) (c c' : Chain) : Prop where
  record : StoredRecord s (chainAccount s c' 0)
  pda : Kit.createProgramAddress [Kit.tagBytes tagAuth,keyAt s (entry s 0),⟨#[s.readU8 (dataPtr s+1)]⟩] pid = some (keyAt s (entry s 5))
  window : s.slot ≤ begins s ∧ begins s < ends s
  budget : 0 < budgetOf s (dataPtr s) ∧ budgetOf s (dataPtr s) < 2^64
  covered : budgetOf s (dataPtr s) ≤ ((chainAccount s c 2).u64 64).toNat
  debit : ((chainAccount s c' 2).u64 64).toNat = ((chainAccount s c 2).u64 64).toNat - budgetOf s (dataPtr s)
  credit : ((chainAccount s c' 3).u64 64).toNat = ((chainAccount s c 3).u64 64).toNat + budgetOf s (dataPtr s)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem settle (hm : Machine s pid) (full : ∀ i < 8, Full s i) (ld : Loads c s)
    (st : Stores c s after c') (ck : CheckedOpen pid s c) (h : Funded s after) : Settlement pid s c c' := by
  obtain ⟨beg,ending,pos,lim,amount,e,f,r,v⟩ := h
  have ret := returned hm full ld ck v
  have finalLen (i : Nat) (hi : i < 8) : after.readU64 (entry s i+80) = s.readU64 (entry s i+80) :=
    (input_word (s := (Probe.packet s e).base) (e := after) ret.inputs (show InRegion (entry s i) from (hm.laid.2 _ (Nat.le_of_lt (full i hi).1)).1) 80 (by decide)).trans
      (Probe.base_len hm full v i hi)
  have fresh : (chainAccount s c 0).len = 152 := ck.1.2.2.2.1
  have size : after.readU64 (entry s 0+80) = 152 :=
    (finalLen 0 (by decide)).trans ((ld_len ld (full 0 (by decide))).symm.trans fresh)
  have word (o off val : UInt64) (idx : (88 : UInt64)+o = off) (small : o.toNat+8 ≤ 152)
      (inside : off.toNat ≤ 232) (lookup : lookupWord (withClock s e) (entry s 0+off) (recordWrites s) = some val) :
      (chainAccount s c' 0).u64 o = val := by
    rw [show (chainAccount s c' 0).u64 o = _ from st_u64 st (full 0 (by decide)) o (by rw [size]; exact small),UInt64.add_assoc,idx]
    exact (farm_word hm full v ret off inside).trans (image_word _ _ _ lookup)
  have saved : StoredRecord s (chainAccount s c' 0) :=
    ⟨word 0 88 (0x3130304d5241464c) rfl (by decide) (by decide) rfl,
     word 8 96 (bump s) rfl (by decide) (by decide) rfl,
     word 16 104 (keyWord s 7 8) rfl (by decide) (by decide) rfl,
     word 24 112 (keyWord s 7 16) rfl (by decide) (by decide) rfl,
     word 32 120 (keyWord s 7 24) rfl (by decide) (by decide) rfl,
     word 40 128 (keyWord s 7 32) rfl (by decide) (by decide) rfl,
     word 48 136 (keyWord s 3 8) rfl (by decide) (by decide) rfl,
     word 56 144 (keyWord s 3 16) rfl (by decide) (by decide) rfl,
     word 64 152 (keyWord s 3 24) rfl (by decide) (by decide) rfl,
     word 72 160 (keyWord s 3 32) rfl (by decide) (by decide) rfl,
     word 80 168 (rate s) rfl (by decide) (by decide) rfl,
     word 88 176 (begins s) rfl (by decide) (by decide) rfl,
     word 96 184 (ends s) rfl (by decide) (by decide) rfl,
     word 104 192 (0) rfl (by decide) (by decide) rfl,
     word 112 200 (begins s) rfl (by decide) (by decide) rfl,
     word 120 208 (0) rfl (by decide) (by decide) rfl,
     word 128 216 (0) rfl (by decide) (by decide) rfl,
     word 136 224 (0) rfl (by decide) (by decide) rfl,
     word 144 232 (0) rfl (by decide) (by decide) rfl⟩
  let x := Funding.packet s e
  have suf := Funding.initial_suffix hm full v.agreement
  have balance (i : Nat) (hi : i < 8) (later : 2 ≤ i) (bound : 165 ≤ x.base.readU64 (entry s i+80)) :
      (chainAccount s c i).u64 64 = s.readU64 (entry s i+152) ∧
      (chainAccount s c' i).u64 64 = after.readU64 (entry s i+152) := by
    rw [suffix_len suf hm (full i hi) later] at bound
    have enough := UInt64.le_iff_toNat_le.mp bound
    change 165 ≤ _ at enough
    have pre : (64 : UInt64).toNat + 8 ≤ (s.readU64 (entry s i+80)).toNat := by change 64+8 ≤ _; omega
    have post := st_u64 st (full i hi) 64 (by rw [finalLen i hi]; exact pre)
    simpa only [UInt64.add_assoc,UInt64.reduceAdd] using And.intro (ld_u64 ld (full i hi) 64 pre) post
  obtain ⟨s0,s1⟩ := balance 2 (by decide) (by decide) v.paid.sourceSize
  obtain ⟨d0,d1⟩ := balance 3 (by decide) (by decide) v.paid.destSize
  obtain ⟨covered,debit,credit⟩ := final_balances hm full v ret
  rw [amount] at covered debit credit
  refine ⟨saved,ret.authority,⟨beg,ending⟩,⟨pos,lim⟩,?_,?_,?_⟩
  · rwa [s0]
  · rwa [s0,s1]
  · rwa [d0,d1]

theorem open_settlement_from_entry (hm : Machine s pid) (ld : Loads c s) (st : Stores c s after c')
    (tag : s.mem (dataPtr s) = 0) (ok : (ofBuild lean_farms).run s after) :
    CheckedOpen pid s c ∧ Settlement pid s c c' := by
  obtain ⟨ck,funded⟩ := open_funded_from_entry hm ld tag ok
  exact ⟨ck,settle hm (classify_success s hm.laid ok).1 ld st ck funded⟩

end FarmAudit.Guard.Opening
