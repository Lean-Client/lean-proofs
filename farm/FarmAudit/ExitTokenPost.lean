import FarmAudit.ExitObservedPacket
namespace FarmAudit.Guard.Exit
open LeanSVM Spec Spec.Built FarmSafety Parser
open Pay.Invoke (TokenKeys suffix_bytes32)

structure Payment (x : ExitPacket) (after : SvmState) : Prop where
  move : LeanFarms.Moved x.initial after (x.account 4) (x.account 5) (x.account 3) (x.account 6) x.amount
  effect : TransferEffect x.cpiState after (x.account 4+152) (x.account 3+152) x.amount

private theorem checked {P : Kit.Mem → UInt64 → UInt64 → Prop} (t after : SvmState) (ix : CpiInvocation)
    (src mint dst auth : CpiAccountInfo) (a b c d : UInt64)
    (ptr : src.dataPtr = a+88) (mp : mint.keyPtr = b+8) (dp : dst.dataPtr = c+88) (ap : auth.keyPtr = d+8)
    (spec : Kit.TransferCheckedSpecFor P t.cpiHandler k) (pk : Kit.key t ix.progKeyPtr = k)
    (valid : P t.mem mint.dataPtr mint.dataLen) (resp : (t.cpiHandler t.mem ix).1 = 0)
    (invoke : sysInvokeSignedC ip ips il sp sl t = .ok 0 after)
    (args : ix = decodeCpiInvocation t.mem ip ips il sp sl)
    (length : 10 ≤ ix.dataLen) (op : t.mem ix.dataPtr = 12) (infos : ix.infos = [src,mint,dst,auth])
    (apart : Kit.Apart (src.dataPtr+64) (dst.dataPtr+64)) (sz : src.dataLen ≤ 10485760 ∧ dst.dataLen ≤ 10485760) :
    TokenKeys t a b c d ∧
    (t.readU64 (ix.dataPtr+1)).toNat ≤ (t.readU64 (a+152)).toNat ∧
    TransferEffect t after (a+152) (c+152) (t.readU64 (ix.dataPtr+1)) := by
  obtain ⟨vs,ds,au,_⟩ := spec _ ix src mint dst auth [] pk length op infos valid resp
  obtain ⟨_,_,_,_,debit,fits,credit,_,frame⟩ := Kit.sysInvokeSignedC_transferChecked spec invoke args pk length op infos apart sz valid
  rw [ptr,mp] at vs; rw [dp,mp] at ds; rw [ptr,ap,UInt64.add_assoc] at au
  have srcEq : src.dataPtr+64 = a+152 := ptr ▸ UInt64.add_assoc ..
  have dstEq : dst.dataPtr+64 = c+152 := dp ▸ UInt64.add_assoc ..
  rw [srcEq] at debit fits; rw [dstEq] at credit; rw [srcEq,dstEq] at frame
  exact ⟨⟨vs,ds,au⟩,fits,debit,credit,frame⟩

private theorem mint_valid {a : Account} {t : SvmState} {p : UInt64} (i : CpiAccountInfo)
    (dp : i.dataPtr = p+88) (ml : i.dataLen = a.len) (v : a.Same (view t p)) (ext : Mint2022Ok a.data a.len) :
    Mint2022Ok (fun j => t.mem (i.dataPtr+j)) i.dataLen := by
  rw [dp,ml]; exact LeanFarms.Mint2022Ok.congr (fun j hj => v.2.2 j hj) ext

theorem token_post (x : ExitPacket) (hm : Machine x.initial pid) (ld : Loads c x.initial)
    (full : ∀ i < 8, Full x.initial i) (base : SuffixAgrees x.initial x.base)
    (saved : SavedPacket x) (v : Visit x after) (facts : InputsCertified pid c x.initial) : Payment x after := by
  obtain ⟨_,_,_,_,_,program,ext⟩ := facts
  let src := viewInfo x 4 0x200002f10
  let mint := viewInfo x 5 0x200002f48
  let dst := viewInfo x 3 0x200002f80
  let auth := viewInfo x 6 0x200002fb8
  have su := invocation_suffix x saved base
  have key : Kit.bytesAt x.cpiState.mem x.invocation.progKeyPtr 32 = keyAt x.initial (x.account 7) := by
    rw [decoded_instruction]; exact Pay.Invoke.suffix_key hm (full 7 (by decide)) (by decide) su
  have infos : x.invocation.infos = [src,mint,dst,auth] := by rw [decoded_instruction]; rfl
  obtain ⟨len,op,amount,_⟩ := decoded_payload x
  have size (i : Nat) (hi : i < 8) (lo : 2 ≤ i) : x.base.readU64 (x.account i+80) ≤ 10485760 := by
    rw [suffix_len base hm (full i hi) lo]; exact UInt64.le_iff_toNat_le.mpr (LeanFarms.entry_len hm.laid (full i hi))
  have finish {P : Kit.Mem → UInt64 → UInt64 → Prop} {k}
      (spec : Kit.TransferCheckedSpecFor P x.cpiState.cpiHandler k)
      (pk : Kit.key x.cpiState x.invocation.progKeyPtr = k) (valid : P x.cpiState.mem mint.dataPtr mint.dataLen) :=
    checked x.cpiState after x.invocation src mint dst auth (x.account 4) (x.account 5) (x.account 3) (x.account 6)
      rfl rfl rfl rfl spec pk valid v.response v.invoke rfl (by rw [len]; decide) op infos
      (balances_apart hm (full 3 (by decide)) (full 4 (by decide))) ⟨size 4 (by decide) (by decide),size 3 (by decide) (by decide)⟩
  have res : TokenKeys x.cpiState (x.account 4) (x.account 5) (x.account 3) (x.account 6) ∧
      x.amount.toNat ≤ (x.cpiState.readU64 (x.account 4+152)).toNat ∧
      TransferEffect x.cpiState after (x.account 4+152) (x.account 3+152) x.amount := by
    rw [← amount]
    rcases program with h | h
    · exact finish (P := fun _ _ _ => True) (by rw [v.handler]; exact hm.token) (LeanFarms.tokenProgram_key_iff.mpr (key.trans h)) trivial
    · have ml : mint.dataLen = (chainAccount x.initial c 5).len :=
        (suffix_len base hm (full 5 (by decide)) (by decide)).trans (LeanFarms.ld_len ld (full 5 (by decide))).symm
      have same := @suffix_view x.initial x.cpiState pid c 5 su hm ld (full 5 (by decide)) (by decide)
      have valid : Mint2022Ok (fun j => x.cpiState.mem (mint.dataPtr+j)) mint.dataLen :=
        @mint_valid (chainAccount x.initial c 5) x.cpiState (x.account 5) mint rfl ml same ext
      exact finish (P := fun mem p n => Mint2022Ok (fun j => mem (p+j)) n) (by rw [v.handler]; exact hm.token2022)
        (LeanFarms.token2022_key_iff.mpr (key.trans h)) valid
  obtain ⟨⟨vs,ds,au⟩,fits,effect⟩ := res
  have cp (i : Nat) (h : i<8) (l : 2≤i) (o : UInt64) (sm : o.toNat ≤ 120) :=
    suffix_bytes32 hm (full i h) l su o sm
  have cw (i : Nat) (h : i<8) (l : 2≤i) := Pay.Invoke.suffix_word hm (full i h) l su 152 (by decide)
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,effect⟩
  · exact (cp 4 (by decide) (by decide) 88 (by decide)).symm.trans (vs.trans (cp 5 (by decide) (by decide) 8 (by decide)))
  · exact (cp 3 (by decide) (by decide) 88 (by decide)).symm.trans (ds.trans (cp 5 (by decide) (by decide) 8 (by decide)))
  · exact (cp 4 (by decide) (by decide) 120 (by decide)).symm.trans (au.trans (cp 6 (by decide) (by decide) 8 (by decide)))
  · rw [← cw 4 (by decide) (by decide)]; exact fits
  · rw [← cw 4 (by decide) (by decide)]; exact effect.debit
  · rw [← cw 3 (by decide) (by decide)]; exact effect.credit

end FarmAudit.Guard.Exit
