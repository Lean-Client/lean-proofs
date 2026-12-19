import FarmAudit.OpenFundingReturn
namespace FarmAudit.Guard.Opening.Funding
open LeanSVM Spec Spec.Built FarmSafety Parser

structure PaidTransfer (x : Tx) (after : SvmState) : Prop where
  effect : TransferEffect x.cpiState after (x.account 2+152) (x.account 3+152) x.amount
  covered : x.amount.toNat ≤ (x.cpiState.readU64 (x.account 2+152)).toNat
  sourceSize : 165 ≤ x.base.readU64 (x.account 2+80)
  destSize : 165 ≤ x.base.readU64 (x.account 3+80)

private theorem apply_token {P : Kit.Mem → UInt64 → UInt64 → Prop} (x : Tx)
    (t : SvmState) (ix : CpiInvocation) (src mint dst auth : CpiAccountInfo)
    (eqt : t = x.cpiState) (spec : Kit.TransferCheckedSpecFor P t.cpiHandler k)
    (key : Kit.key t ix.progKeyPtr = k) (mintOk : P t.mem mint.dataPtr mint.dataLen)
    (resp : (t.cpiHandler t.mem ix).1 = 0)
    (invoke : sysInvokeSignedC 0x200002ea8 0x200002f10 4 0 0 t = .ok 0 after)
    (args : ix = decodeCpiInvocation t.mem 0x200002ea8 0x200002f10 4 0 0)
    (len : ix.dataLen = 10) (op : t.mem ix.dataPtr = 12) (amount : t.readU64 (ix.dataPtr+1) = x.amount)
    (infos : ix.infos = [src,mint,dst,auth]) (apart : Kit.Apart (src.dataPtr+64) (dst.dataPtr+64))
    (size : src.dataLen ≤ 10485760 ∧ dst.dataLen ≤ 10485760)
    (srcPtr : src.dataPtr+64 = x.account 2+152) (dstPtr : dst.dataPtr+64 = x.account 3+152)
    (sl : src.dataLen = x.base.readU64 (x.account 2+80)) (dl : dst.dataLen = x.base.readU64 (x.account 3+80)) :
    PaidTransfer x after := by
  have length : 10 ≤ ix.dataLen := by rw [len]; decide
  obtain ⟨_,_,_,_,_,_,hsl,hdl,_⟩ := spec _ ix src mint dst auth [] key length op infos mintOk resp
  obtain ⟨_,_,_,_,debit,fits,credit,_,frame⟩ := Kit.sysInvokeSignedC_transferChecked spec invoke args key length op infos apart size mintOk
  rw [srcPtr,amount] at debit fits
  rw [dstPtr,amount] at credit
  rw [srcPtr,dstPtr] at frame
  rw [sl] at hsl
  rw [dl] at hdl
  subst t
  exact ⟨⟨debit,credit,frame⟩,fits,hsl,hdl⟩

private theorem mint_memory {a : Account} {t : SvmState} {p : UInt64}
    (i : CpiAccountInfo) (dp : i.dataPtr = p+88) (ml : i.dataLen = a.len)
    (v : a.Same (view t p)) (ext : Mint2022Ok a.data a.len) :
    Mint2022Ok (fun j => t.mem (i.dataPtr+j)) i.dataLen := by
  rw [dp,ml]
  exact LeanFarms.Mint2022Ok.congr (fun j hj => v.2.2 j hj) ext

private theorem funding_apart (hm : Machine s pid) (src : Full s 2) (dst : Full s 3) :
    Kit.Apart (entry s 2+88+64) (entry s 3+88+64) := by
  have s2 : InRegion (entry s 2) := (hm.laid.2 _ (Nat.le_of_lt src.1)).1
  have s3 : InRegion (entry s 3) := (hm.laid.2 _ (Nat.le_of_lt dst.1)).1
  obtain ⟨_,u2⟩ := s2
  obtain ⟨_,u3⟩ := s3
  have gap := LeanFarms.entry_apart hm.laid (i := 2) (j := 3) (by decide) (Nat.le_of_lt dst.1) src
  unfold Kit.Apart
  simp only [UInt64.le_iff_toNat_le,UInt64.toNat_add,UInt64.reduceToNat]
  exact ⟨Or.inl (by omega),by omega,by omega⟩

theorem initial_suffix (hm : Machine s pid) (full : ∀ i < 8, Full s i) (ag : InputAgrees s e) :
    SuffixAgrees s (initialized s e) := by
  have gap := LeanFarms.entry_apart hm.laid (i := 0) (j := 2) (by decide)
    (Nat.le_of_lt (full 2 (by decide)).1) (full 0 (by decide))
  rw [LeanFarms.entry_zero] at gap
  change 0x400000008 + _ + 10336 ≤ _ at gap
  intro a ha
  exact (record_frame _ (recordWrites s) rfl a (Or.inr (by omega))).trans (clock_inputs ag _ (by omega))

theorem paid_transfer (x : Tx) (hm : Machine x.initial pid) (ld : Loads c x.initial)
    (full : ∀ i < 8, Full x.initial i) (sf : SuffixAgrees x.initial x.base)
    (hh : x.cpiState.cpiHandler = x.initial.cpiHandler) (response : x.response.1 = 0) (invoke : sysInvokeSignedC 0x200002ea8 0x200002f10 4 0 0 x.cpiState = .ok 0 after)
    (program : keyAt x.initial (x.account 6) = tokenProgramId ∨ keyAt x.initial (x.account 6) = token2022ProgramId)
    (ext : Mint2022Ok (chainAccount x.initial c 4).data (chainAccount x.initial c 4).len) : PaidTransfer x after := by
  let src := viewInfo x 2 0x200002f10
  let mint := viewInfo x 4 0x200002f48
  let dst := viewInfo x 3 0x200002f80
  let auth := viewInfo x 1 0x200002fb8
  have rg : Region x := ⟨fun i hi => (hm.laid.2 _ (Nat.le_of_lt (full i hi).1)).1⟩
  have suffix : SuffixAgrees x.initial x.cpiState := fun a ha =>
    (image_agrees x.base (writesInvokeFrame x) rfl a (Nat.le_trans (rg.region 2 (by decide)).1 ha)).trans (sf a ha)
  have key : Kit.bytesAt x.cpiState.mem x.invocation.progKeyPtr 32 = keyAt x.initial (x.account 6) := by
    rw [decoded_instruction]; exact Pay.Invoke.suffix_key hm (full 6 (by decide)) (by decide) suffix
  have infos : x.invocation.infos = [src,mint,dst,auth] := by rw [decoded_instruction]; rfl
  have sz (i : Nat) (hi : i < 8) (lo : 2 ≤ i) : x.base.readU64 (x.account i+80) ≤ 10485760 := by
    rw [suffix_len sf hm (full i hi) lo]; exact UInt64.le_iff_toNat_le.mpr (LeanFarms.entry_len hm.laid (full i hi))
  have atSrc : src.dataPtr+64 = x.account 2+152 := UInt64.add_assoc ..
  have atDst : dst.dataPtr+64 = x.account 3+152 := UInt64.add_assoc ..
  obtain ⟨len,op,amount,_⟩ := decoded_payload x
  have finish {P : Kit.Mem → UInt64 → UInt64 → Prop} {k}
      (spec : Kit.TransferCheckedSpecFor P x.cpiState.cpiHandler k)
      (pk : Kit.key x.cpiState x.invocation.progKeyPtr = k) (valid : P x.cpiState.mem mint.dataPtr mint.dataLen) :=
    apply_token x x.cpiState x.invocation src mint dst auth rfl spec pk valid response invoke rfl
      len op amount infos (funding_apart hm (full 2 (by decide)) (full 3 (by decide)))
      ⟨sz 2 (by decide) (by decide),sz 3 (by decide) (by decide)⟩ atSrc atDst rfl rfl
  rcases program with classic|extended
  · exact finish (P := fun _ _ _ => True) (by rw [hh]; exact hm.token) (LeanFarms.tokenProgram_key_iff.mpr (key.trans classic)) trivial
  · have ml : mint.dataLen = (chainAccount x.initial c 4).len :=
      (suffix_len sf hm (full 4 (by decide)) (by decide)).trans (LeanFarms.ld_len ld (full 4 (by decide))).symm
    have valid : Mint2022Ok (fun i => x.cpiState.mem (mint.dataPtr+i)) mint.dataLen :=
      @mint_memory (chainAccount x.initial c 4) x.cpiState (x.account 4) mint rfl ml
        (@suffix_view x.initial x.cpiState pid c 4 suffix hm ld (full 4 (by decide)) (by decide)) ext
    exact finish (P := fun mem p n => Mint2022Ok (fun i => mem (p+i)) n)
      (by rw [hh]; exact hm.token2022) (LeanFarms.token2022_key_iff.mpr (key.trans extended)) valid
end FarmAudit.Guard.Opening.Funding
