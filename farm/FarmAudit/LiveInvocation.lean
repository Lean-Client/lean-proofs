import FarmAudit.AccountEvidence
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

/-- The token handler's acceptance criteria, evaluated on a decoded exit packet. -/
theorem live_invocation (x : ExitPacket) (t : SvmState) (ix : CpiInvocation)
    (machine : Machine x.initial pid) (loads : Loads c x.initial)
    (call : ExitCall LeanFarms.adapter pid c x.initial p d) (inv : LeanFarms.Inv pid c)
    (base : SuffixAgrees x.initial x.base) (suf : SuffixAgrees x.initial t)
    (keys : ∀ i < 8, Kit.bytesAt t.mem (x.account i+8) 32 = keyAt x.initial (x.account i))
    (shape : ix = ⟨x.account 7+8,0x200002ed0,4,0x200002ff0,10,exitInfos x,0x200001ff0,1⟩)
    (metas : Kit.decodeMetas t.mem ix.metasPtr ix.metasLen.toNat = exitMetas x)
    (op : t.mem ix.dataPtr = 12) (amt : Kit.rd t.mem (ix.dataPtr+1) = x.amount)
    (dec : t.mem (ix.dataPtr+9) = x.decimals)
    (auth : Kit.Derived t.mem ix pid (Kit.bytesAt t.mem (x.account 6+8) 32))
    (live : TransferCheckedLive t.cpiHandler (Signed x.initial) pid) : (t.cpiHandler t.mem ix).1 = 0 := by
  let v := vaultOf c p
  let src := viewInfo x 4 0x200002f10
  let mint := viewInfo x 5 0x200002f48
  let dst := viewInfo x 3 0x200002f80
  let au := viewInfo x 6 0x200002fb8
  have vkey : keyAt x.initial (x.account 4) = v := call.vault
  have mkey : keyAt x.initial (x.account 5) = tokenMint (c v) := call.mint
  have dkey : keyAt x.initial (x.account 3) = d := call.dest
  have ev := account_evidence x machine loads call base t suf
  obtain ⟨vs,vl,vi⟩ := ev 4 (by decide) (by decide) 0x200002f10 (by decide)
  obtain ⟨ms,ml,mi⟩ := ev 5 (by decide) (by decide) 0x200002f48 (by decide)
  obtain ⟨ds,dl,di⟩ := ev 3 (by decide) (by decide) 0x200002f80 (by decide)
  have ai := (ev 6 (by decide) (by decide) 0x200002fb8 (by decide)).2.2
  have va : chainAccount x.initial c 4 = c v := congrArg c vkey
  have ma : chainAccount x.initial c 5 = c (tokenMint (c v)) := congrArg c mkey
  have da : chainAccount x.initial c 3 = c d := congrArg c dkey
  rw [va] at vs vl
  rw [ma] at ms ml
  rw [da] at ds dl
  obtain ⟨vp,vst,vnat⟩ := call.vaultLive
  obtain ⟨down,dp,dstt,dnat,dm,ov⟩ := call.destToken
  obtain ⟨mown,init,mc⟩ := call.mintLive
  have srcOk : TokenInfo (c v).owner t.mem src := token_from_view vs vl rfl rfl rfl vp vst vnat
  have dstOk : TokenInfo (c v).owner t.mem dst := token_from_view ds dl rfl rfl down dp dstt dnat
  have mintOk : MintInfo (c v).owner t.mem mint := mint_from_view ms ml rfl rfl mown init mc
  have vsz := (LeanFarms.Plain.le vp).1
  have dsz := (LeanFarms.Plain.le dp).1
  have srcMint := raw_mint_key vs 0 (Nat.le_trans (by decide) vsz)
  have dstMint := raw_mint_key ds 0 (Nat.le_trans (by decide) dsz)
  rw [UInt64.add_zero] at srcMint dstMint
  have wf (j : Nat) (hj : j < 8) (lo : 2 ≤ j) (w : x.initial.readU8 (x.account j+2) ≠ 0) (ip : UInt64) :
      (viewInfo x j ip).isWritable = true := by
    change (x.base.mem (x.account j+2) != 0) = true
    rw [suffix_at base machine (call.full j hj) lo 2 (by decide)]
    exact bne_iff_ne.mpr w
  refine live t.mem ix src mint dst au (c v).owner (mc.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
    ?_ (by rw [shape]) op (by rw [shape]; rfl) vi mi di ai ?_
    (wf 4 (by decide) (by decide) call.writable.2.2.1 _) (wf 3 (by decide) (by decide) call.writable.2.2.2 _)
    srcOk dstOk mintOk ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Or.inr auth)
  · rw [shape]; exact (keys 7 (by decide)).trans call.token
  · rw [metas]; rfl
  · exact srcMint.trans ((keys 5 (by decide)).trans mkey).symm
  · exact dstMint.trans (dm.trans ((keys 5 (by decide)).trans mkey).symm)
  · rw [dec]
    change t.mem (x.account 5+88+44) = _
    rw [UInt64.add_assoc]
    exact suffix_at suf machine (call.full 5 (by decide)) (by decide) 132 (by decide)
  · exact (raw_mint_key vs 32 (Nat.le_trans (by decide) vsz)).trans ((keys 6 (by decide)).trans call.auth).symm
  · intro eq
    have clash := (keys 4 (by decide)).symm.trans (eq.trans (keys 3 (by decide)))
    exact (by decide : (4 : Nat) ≠ 3) (machine.distinct 4 3 (call.full 4 (by decide)) (call.full 3 (by decide)) clash)
  · rw [amt]
    change x.amount.toNat ≤ (Kit.rd t.mem (x.account 4+88+64)).toNat
    rw [raw_balance vs vsz,exit_amount _ loads call]
    exact stake_covered call inv
  · rw [amt]
    change (Kit.rd t.mem (x.account 3+88+64)).toNat + x.amount.toNat < _
    rw [raw_balance ds dsz,exit_amount _ loads call]; exact ov
end FarmAudit
