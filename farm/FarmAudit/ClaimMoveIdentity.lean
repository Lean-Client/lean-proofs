import FarmAudit.ClaimInputFrame
namespace FarmAudit.Guard.Pay.Invoke
open LeanSVM Spec Spec.Built FarmSafety Parser

structure TokenKeys (s : SvmState) (src mint dst auth : UInt64) : Prop where
  vaultMint : Kit.bytesAt s.mem (src+88) 32 = Kit.bytesAt s.mem (mint+8) 32
  userMint : Kit.bytesAt s.mem (dst+88) 32 = Kit.bytesAt s.mem (mint+8) 32
  vaultOwner : Kit.bytesAt s.mem (src+120) 32 = Kit.bytesAt s.mem (auth+8) 32

private theorem keys_of_done (t : SvmState) (ix : CpiInvocation) (src mint dst auth : CpiAccountInfo)
    (s m d a : UInt64) (hs : src.dataPtr = s+88) (hm : mint.keyPtr = m+8)
    (hd : dst.dataPtr = d+88) (ha : auth.keyPtr = a+8)
    (done_ : Kit.TransferCheckedDone t.mem ix src mint dst auth mem') : TokenKeys t s m d a := by
  obtain ⟨vs,ds,au,_⟩ := done_
  rw [hs,hm] at vs; rw [hd,hm] at ds; rw [hs,ha,UInt64.add_assoc] at au
  exact ⟨vs,ds,au⟩

private theorem accepted_ids (t : SvmState) (ix : CpiInvocation) (src mint dst auth : CpiAccountInfo)
    (spec : Kit.TransferCheckedSpecFor P t.cpiHandler k)
    (key : Kit.key t ix.progKeyPtr = k) (length : 10 ≤ ix.dataLen) (op : t.mem ix.dataPtr = 12)
    (infos : ix.infos = [src,mint,dst,auth]) (valid : P t.mem mint.dataPtr mint.dataLen)
    (resp : (t.cpiHandler t.mem ix).1 = 0) :
    Kit.TransferCheckedDone t.mem ix src mint dst auth (t.cpiHandler t.mem ix).2 :=
  spec t.mem ix src mint dst auth [] key length op infos valid resp

private theorem mint_valid {a : Account} {t : SvmState} {p : UInt64} (i : CpiAccountInfo)
    (dp : i.dataPtr = p+88) (ml : i.dataLen = a.len) (v : a.Same (view t p)) (ext : Mint2022Ok a.data a.len) :
    Mint2022Ok (fun j => t.mem (i.dataPtr+j)) i.dataLen := by
  rw [dp,ml]; exact LeanFarms.Mint2022Ok.congr (fun j hj => v.2.2 j hj) ext

theorem checked_keys (x : Tx) (hm : Machine x.initial pid) (ld : Loads c x.initial)
    (full : ∀ i < 8, Full x.initial i) (sf : SuffixAgrees x.initial x.base)
    (hh : x.cpiState.cpiHandler = x.initial.cpiHandler) (visit : Visit x after)
    (program : keyAt x.initial (x.account 7) = tokenProgramId ∨ keyAt x.initial (x.account 7) = token2022ProgramId)
    (ext : Mint2022Ok (chainAccount x.initial c 5).data (chainAccount x.initial c 5).len) :
    TokenKeys x.cpiState (x.account 4) (x.account 5) (x.account 3) (x.account 6) := by
  let src := viewInfo x 4 0x200002f10
  let mint := viewInfo x 5 0x200002f48
  let dst := viewInfo x 3 0x200002f80
  let auth := viewInfo x 6 0x200002fb8
  have rg : Region x := ⟨fun i hi => (hm.laid.2 _ (Nat.le_of_lt (full i hi).1)).1⟩
  have su := staged_suffix x rg sf
  have key : Kit.bytesAt x.cpiState.mem x.invocation.progKeyPtr 32 = keyAt x.initial (x.account 7) := by
    rw [decoded_instruction]; exact suffix_key hm (full 7 (by decide)) (by decide) su
  have infos : x.invocation.infos = [src,mint,dst,auth] := by rw [decoded_instruction]; rfl
  obtain ⟨len,op,_⟩ := decoded_payload x
  have length : 10 ≤ x.invocation.dataLen := by rw [len]; decide
  have finish {P : Kit.Mem → UInt64 → UInt64 → Prop} {k}
      (spec : Kit.TransferCheckedSpecFor P x.cpiState.cpiHandler k)
      (pk : Kit.key x.cpiState x.invocation.progKeyPtr = k) (valid : P x.cpiState.mem mint.dataPtr mint.dataLen) :=
    keys_of_done x.cpiState x.invocation src mint dst auth (x.account 4) (x.account 5) (x.account 3) (x.account 6)
      rfl rfl rfl rfl (accepted_ids x.cpiState x.invocation src mint dst auth spec pk length op infos valid visit.response)
  rcases program with classic|extended
  · exact finish (P := fun _ _ _ => True) (by rw [hh]; exact hm.token) (LeanFarms.tokenProgram_key_iff.mpr (key.trans classic)) trivial
  · have ml : mint.dataLen = (chainAccount x.initial c 5).len :=
      (suffix_len sf hm (full 5 (by decide)) (by decide)).trans (LeanFarms.ld_len ld (full 5 (by decide))).symm
    have valid := @mint_valid (chainAccount x.initial c 5) x.cpiState (x.account 5) mint rfl ml
      (@suffix_view x.initial x.cpiState pid c 5 su hm ld (full 5 (by decide)) (by decide)) ext
    exact finish (P := fun mem p n => Mint2022Ok (fun i => mem (p+i)) n)
      (by rw [hh]; exact hm.token2022) (LeanFarms.token2022_key_iff.mpr (key.trans extended)) valid

theorem suffix_bytes32 (hm : Machine s pid) (full : Full s i) (hi : 2 ≤ i) (sf : SuffixAgrees s t)
    (off : UInt64) (small : off.toNat ≤ 120) :
    Kit.bytesAt t.mem (entry s i+off) 32 = Kit.bytesAt s.mem (entry s i+off) 32 := by
  apply LeanFarms.bytesAt_eq_iff.mpr
  intro j hj
  rw [UInt64.add_assoc]
  apply suffix_at sf hm full hi
  rw [UInt64.toNat_add,UInt64.toNat_ofNat']; omega

theorem moved_from_entry (hm : Machine s pid) (ld : Loads c s) (tag : s.mem (dataPtr s) = 2)
    (ok : (ofBuild lean_farms).run s after) :
    ∃ amt : UInt64, amt.toNat = owed s ∧ LeanFarms.Moved s after (entry s 4) (entry s 5) (entry s 3) (entry s 6) amt := by
  obtain ⟨e,slot,lo,hi,total,amt,k,due,_,_,_,ag,hh,v⟩ := invocation_from_entry hm ld tag ok
  let x : Tx := ⟨s,booked s e slot lo hi total,amt,k⟩
  obtain ⟨full,_⟩ := classify_success s hm.laid ok
  obtain ⟨_,_,_,_,_,program,ext⟩ := signed_position_from_entry hm ld (Or.inl tag) ok
  have sf : SuffixAgrees s x.base := booked_suffix hm full ag
  have handler : x.cpiState.cpiHandler = s.cpiHandler := v.handler.trans hh
  obtain ⟨vs,ds,au⟩ := checked_keys x hm ld full sf handler v program ext
  have p := paid_transfer x hm ld full sf handler v program ext
  have su := staged_suffix x ⟨fun i hi => (hm.laid.2 _ (Nat.le_of_lt (full i hi).1)).1⟩ sf
  have cp (i : Nat) (h : i<8) (l : 2≤i) (o : UInt64) (sm : o.toNat ≤ 120) :=
    suffix_bytes32 hm (full i h) l su o sm
  have cw (i : Nat) (h : i<8) (l : 2≤i) := suffix_word hm (full i h) l su 152 (by decide)
  refine ⟨amt,due,?_,?_,?_,?_,?_,?_⟩
  · exact (cp 4 (by decide) (by decide) 88 (by decide)).symm.trans (vs.trans (cp 5 (by decide) (by decide) 8 (by decide)))
  · exact (cp 3 (by decide) (by decide) 88 (by decide)).symm.trans (ds.trans (cp 5 (by decide) (by decide) 8 (by decide)))
  · exact (cp 4 (by decide) (by decide) 120 (by decide)).symm.trans (au.trans (cp 6 (by decide) (by decide) 8 (by decide)))
  · rw [← cw 4 (by decide) (by decide)]; exact p.covered
  · rw [← cw 4 (by decide) (by decide)]; exact p.effect.debit
  · rw [← cw 3 (by decide) (by decide)]; exact p.effect.credit
end FarmAudit.Guard.Pay.Invoke
