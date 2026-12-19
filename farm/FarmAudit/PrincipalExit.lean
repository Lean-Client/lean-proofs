import FarmAudit.RewardBridge
namespace FarmAudit.Principal
open LeanSVM Spec Spec.Built FarmSafety

theorem amount_le_total (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) (facts : PrincipalFacts pid c p)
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
  have le := facts.total
  have posRegion : InRegion (entry s 1) := (machine.laid.2 1 (Nat.le_of_lt f1.1)).1
  have farmRegion : InRegion (entry s 0) := (machine.laid.2 0 (Nat.zero_le _)).1
  rw [record_word agree posRegion 160 (by decide),record_word agree farmRegion 224 (by decide)]
  exact amt ▸ total ▸ le

theorem start_after_stake_writes (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) (facts : PrincipalFacts pid c p) :
    ∃ n m, Run n (start lean_farms s) m ∧ m.pc = 552 ∧ StakeWritten s m := by
  obtain ⟨_,⟨r,k,fs,e⟩,path,pc,zero,stack,agree,loc⟩ := start_after_position machine loads call
  change k = 539 at pc
  subst k
  change r 0 = 0 at zero
  change ExitLocals s e (r 6) (r 7) (r 8) (r 9) (r 10) at loc
  have posRegion : InRegion (entry s 1) := (machine.laid.2 1 (Nat.le_of_lt (call.full 1 (by decide)).1)).1
  have farmRegion : InRegion (entry s 0) := (machine.laid.2 0 (Nat.zero_le _)).1
  let stake := s.readU64 (stakeAddr s)
  let total := s.readU64 (totalAddr s)
  have hs : e.readU64 (stakeAddr s) = stake := record_word agree posRegion 160 (by decide)
  have ht : e.readU64 (totalAddr s) = total := record_word agree farmRegion 224 (by decide)
  have le := FarmAudit.Principal.amount_le_total machine loads call facts agree
  change e.readU64 (stakeAddr s) ≤ e.readU64 (totalAddr s) at le
  rw [hs,ht] at le
  let a := set r 1 (r 0)
  have p1 : Run _ _ ⟨a,540,fs,e⟩ := path.snoc (movReg _ _ _ r _ _ lean_farms_539)
  have z : a 1 = 0 := zero
  have p2 : Run _ _ ⟨a,541,fs,e⟩ := p1.snoc (by simp only [step,lean_farms_540,Src.get,z]; rfl)
  let b := set a 3 stake
  have p3 : Run _ _ ⟨b,542,fs,e⟩ := p2.snoc (loadWord _ _ _ _ _ _ a fs e lean_farms_541 (congrArg (· + 160) loc.posPtr) hs)
  let c := set b 1 (e.readU8 (b 6 + 96)).toUInt64
  have p4 : Run _ _ ⟨c,543,fs,e⟩ := p3.snoc (by simp only [step,lean_farms_542]; rfl)
  let d := set c 2 total
  have p5 : Run _ _ ⟨d,544,fs,e⟩ := p4.snoc (loadWord _ _ _ _ _ _ c fs e lean_farms_543 (congrArg (· + 224) loc.farmPtr) ht)
  let v := set d 4 (e.readU8 (d 9 + 132)).toUInt64
  have p6 : Run _ _ ⟨v,545,fs,e⟩ := p5.snoc (by simp only [step,lean_farms_544]; rfl)
  have yes : jumpTaken 176 (v 3) (v 2) = true := decide_eq_true le
  have p7 : Run _ _ ⟨v,549,fs,e⟩ := p6.snoc (by simp only [step,lean_farms_545,Src.get,ite_true,yes])
  let w := set v 2 (total - stake)
  have p8 : Run _ _ ⟨w,550,fs,e⟩ := p7.snoc (by simp only [step,lean_farms_549]; rfl)
  let pre := e.writeU64 (totalAddr s) (total - stake)
  have p9 : Run _ _ ⟨w,551,fs,pre⟩ := p8.snoc (storeWord _ _ _ _ _ _ w _ _ lean_farms_550 (congrArg (· + 224) loc.farmPtr) rfl)
  let post := pre.writeU64 (stakeAddr s) 0
  have p10 : Run _ _ ⟨w,552,fs,post⟩ := p9.snoc (by
    simp only [step,lean_farms_551]
    change Out.running ⟨w,552,fs,pre.writeU64 (w 7+160) 0⟩ = _
    rw [show w 7 = entry s 1 from loc.posPtr])
  have gap := LeanFarms.entry_apart machine.laid (i := 0) (j := 1) (by decide)
    (Nat.le_of_lt (call.full 1 (by decide)).1) (call.full 0 (by decide))
  have apart : Far (totalAddr s) 8 (stakeAddr s) 8 := by
    obtain ⟨_,hi0⟩ := farmRegion
    obtain ⟨_,hi1⟩ := posRegion
    unfold Far totalAddr stakeAddr
    simp only [UInt64.toNat_add,show (224 : UInt64).toNat = 224 by decide,show (160 : UInt64).toNat = 160 by decide]
    change (((entry s 0).toNat+224) % (2^64) + 8 ≤ ((entry s 1).toNat+160) % (2^64) ∨ _) ∧ _ ∧ _
    refine ⟨Or.inl (by omega),?_,?_⟩ <;> omega
  have totalPost : post.readU64 (totalAddr s) = total - stake :=
    (r64_w64_far apart).trans (Kit.readU64_writeU64_same _ _ _)
  refine ⟨_,_,p10,rfl,stack,Kit.readU64_writeU64_same _ _ _,totalPost,rfl,e,agree,loc,?_,?_,rfl⟩
  · change (e.readU8 (r 6 + 96)).toUInt64 = _
    rw [loc.farmPtr]
  · change (e.readU8 (r 9 + 132)).toUInt64 = _
    rw [loc.mintPtr]

theorem start_packet (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) (facts : PrincipalFacts pid c p) :
    ∃ n e r fs, Run n (start lean_farms s) ⟨r,552,fs,e⟩ ∧ fs.map Frame.ret = [126] ∧
      SavedPacket ⟨s,e⟩ ∧ PacketRegs ⟨s,e⟩ r ∧ StakeWritten s ⟨r,552,fs,e⟩ := by
  obtain ⟨n,⟨r,k,fs,e⟩,path,pc,done⟩ := FarmAudit.Principal.start_after_stake_writes machine loads call facts
  change k = 552 at pc
  subst k
  obtain ⟨t,agree,loc,bump,dec,effect⟩ := done.saved
  have rg (i : Nat) (h : i < 8) : InRegion (entry s i) :=
    (machine.laid.2 i (Nat.le_of_lt (call.full i h).1)).1
  have farEntry (a : UInt64) (small : a.toNat + 8 ≤ 0x400000000) (i : Nat) (hi : i < 8)
      (off : UInt64) (bound : off.toNat ≤ 248) : Far a 8 (entry s i + off) 8 := by
    obtain ⟨lo,up⟩ := rg i hi
    unfold Far
    rw [UInt64.toNat_add]
    exact ⟨Or.inl (by omega),by omega,by omega⟩
  have saved (a : UInt64) (ha : a.toNat + 8 ≤ 0x400000000) : e.readU64 a = t.readU64 a := by
    change e = _ at effect
    rw [effect,r64_w64_far (farEntry a ha 1 (by decide) 160 (by decide)),r64_w64_far (farEntry a ha 0 (by decide) 224 (by decide))]
  refine ⟨n,e,r,fs,path,done.caller,⟨rg,(saved _ (by decide)).trans loc.vaultSlot,(saved _ (by decide)).trans loc.destSlot,
    (saved _ (by decide)).trans loc.authSlot,(saved _ (by decide)).trans loc.tokenSlot⟩,
    ⟨bump.trans (congrArg UInt8.toUInt64 (input_flag agree (rg 0 (by decide)) 96 (by decide))),done.amount,
    dec.trans (congrArg UInt8.toUInt64 (input_flag agree (rg 5 (by decide)) 132 (by decide))),loc.farmPtr,loc.mintPtr,loc.stackPtr⟩,done⟩

theorem packet_authority (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) (facts : PrincipalFacts pid c p) (done : StakeWritten s m) :
    let x : ExitPacket := ⟨s,m.env⟩
    Kit.Derived x.cpiState.mem x.invocation pid (Kit.bytesAt x.cpiState.mem (x.account 6+8) 32) := by
  let x : ExitPacket := ⟨s,m.env⟩
  change ∃ g ∈ Kit.decodeSeeds x.cpiState.mem x.invocation.seedsPtr x.invocation.seedsLen.toNat, _
  rw [decoded_seeds,packet_key machine call done 6 (by decide),packet_key machine call done 0 (by decide)]
  refine ⟨_,List.mem_cons_self,?_⟩
  have derive := facts.authority
  have farm : keyAt s (entry s 0) = farmOf LeanFarms.adapter c p := call.farm
  have authKey : keyAt s (entry s 6) = tokenOwner (c (vaultOf c p)) := call.auth
  have fl := (loaded_header call loads (e := s) (fun _ _ => rfl)).1
  have byte := LeanFarms.ld_u8 loads (call.full 0 (by decide)) 8 (by rw [fl]; decide)
  change (c (keyAt s (entry s 0))).u8 8 = s.mem (entry s 0 + 88 + 8) at byte
  rw [farm,UInt64.add_assoc] at byte
  change Kit.createProgramAddress [Kit.tagBytes LeanFarms.tagAuth,keyAt s (entry s 0),⟨#[x.bump]⟩] pid = _
  have bump : x.bump = (c (farmOf LeanFarms.adapter c p)).u8 8 := byte.symm
  rw [farm,bump,authKey]; exact derive

theorem live_invocation (x : ExitPacket) (t : SvmState) (ix : CpiInvocation)
    (machine : Machine x.initial pid) (loads : Loads c x.initial)
    (call : ExitCall LeanFarms.adapter pid c x.initial p d) (facts : PrincipalFacts pid c p)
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
    exact facts.balance
  · rw [amt]
    change (Kit.rd t.mem (x.account 3+88+64)).toNat + x.amount.toNat < _
    rw [raw_balance ds dsz,exit_amount _ loads call]; exact ov

private theorem rd_at (t : SvmState) (a : UInt64) : Kit.rd t.mem a = t.readU64 a := rfl

theorem exit_accepts (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) (facts : PrincipalFacts pid c p)
    (live : TransferCheckedLive s.cpiHandler (Signed s) pid) :
    ∃ fuel e r fs, let x : ExitPacket := ⟨s,e⟩
      StakeWritten s ⟨r,552,fs,e⟩ ∧ SavedPacket x ∧ x.cpiState.cpiHandler = s.cpiHandler ∧ x.response.1 = 0 ∧
      run lean_farms fuel (start lean_farms s) = some (.exit 0 x.afterCpi) := by
  obtain ⟨n,e,r,fs,path,stack,saved,regs,done⟩ := FarmAudit.Principal.start_packet machine loads call facts
  let x : ExitPacket := ⟨s,e⟩
  obtain ⟨u,gs,prep,returns,args⟩ := packet_to_invoke x saved r fs regs stack
  have total := run_append path prep
  have hh : x.cpiState.cpiHandler = s.cpiHandler := @run_keeps_handler _ (start lean_farms s) ⟨u,495,gs,x.cpiState⟩ total
  have hl : TransferCheckedLive x.cpiState.cpiHandler (Signed s) pid := Eq.mpr (congrArg (fun h => TransferCheckedLive h (Signed s) pid) hh) live
  have base := stake_suffix machine call done
  have suf := invocation_suffix x saved base
  have keys := packet_key machine call done
  have auth := FarmAudit.Principal.packet_authority machine loads call facts done
  obtain ⟨_,op,amt,dec⟩ := decoded_payload x
  have ok : x.response.1 = 0 := FarmAudit.Principal.live_invocation x x.cpiState x.invocation machine loads call facts base suf keys
    (decoded_instruction x) (decoded_metas x) op ((rd_at x.cpiState _).trans amt) dec auth hl
  have result := (run_prefix total 7).trans (invoke_to_exit x u gs args returns)
  rw [ok] at result
  exact ⟨_,e,r,fs,done,saved,hh,ok,result⟩

theorem exit_effect (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) (facts : PrincipalFacts pid c p)
    (live : TransferCheckedLive s.cpiHandler (Signed s) pid) :
    ∃ n e r fs, let x : ExitPacket := ⟨s,e⟩
      StakeWritten s ⟨r,552,fs,e⟩ ∧ SavedPacket x ∧
      TransferEffect x.cpiState x.afterCpi (x.account 4+152) (x.account 3+152) x.amount ∧
      run lean_farms n (start lean_farms s) = some (.exit 0 x.afterCpi) := by
  obtain ⟨n,e,r,fs,done,saved,hh,ok,path⟩ := FarmAudit.Principal.exit_accepts machine loads call facts live
  let x : ExitPacket := ⟨s,e⟩
  have invoke := invoke_outcome x
  change x.response.1 = 0 at ok
  rw [ok] at invoke
  obtain ⟨_,op,amt,_⟩ := decoded_payload x
  have base := stake_suffix machine call done
  have effect := packet_effect x x.cpiState x.afterCpi x.invocation machine loads call base
    (invocation_suffix x saved base) hh invoke rfl (decoded_instruction x) (packet_key machine call done 7 (by decide)) op amt
  exact ⟨n,e,r,fs,done,saved,effect,path⟩

private theorem add_eq {a b c d : Nat} (h : a=b) (k : c=d) : a+c=b+d := by rw [h,k]

private theorem state_word (t : SvmState) (a : UInt64) : t.readU64 a = Kit.rd t.mem a := rfl

theorem exit_principal (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) (facts : PrincipalFacts pid c p)
    (live : TransferCheckedLive s.cpiHandler (Signed s) pid) :
    ∃ after, (ofBuild lean_farms).run s after ∧ ∀ c', Stores c s after c' →
      stakeOf LeanFarms.adapter c' p = 0 ∧
      tokenAmount (c' d) = tokenAmount (c d) + stakeOf LeanFarms.adapter c p := by
  obtain ⟨n,e,r,fs,done,saved,effect,path⟩ := FarmAudit.Principal.exit_effect machine loads call facts live
  let x : ExitPacket := ⟨s,e⟩
  refine ⟨x.afterCpi,⟨n,path⟩,?_⟩
  intro c' store
  have full : ∀ i < 8, Full s i := call.full
  have far (i : Nat) (hi : i < 8) (off : UInt64) (small : off.toNat ≤ 224)
      (hs : i ≠ 4 ∨ off.toNat+8 ≤ 152 ∨ 160 ≤ off.toNat)
      (hd : i ≠ 3 ∨ off.toNat+8 ≤ 152 ∨ 160 ≤ off.toNat) :
      x.afterCpi.readU64 (x.account i+off) = e.readU64 (x.account i+off) :=
    (frame_word effect (small_fields_far machine (full i hi) (full 4 (by decide)) off 152 small (by decide) hs)
      (small_fields_far machine (full i hi) (full 3 (by decide)) off 152 small (by decide) hd)).trans
      (staged_word x saved i hi off small)
  have len (i : Nat) (hi : i < 8) : x.afterCpi.readU64 (x.account i+80) = (chainAccount s c i).len :=
    ((far i hi 80 (by decide) (Or.inr (Or.inl (by decide))) (Or.inr (Or.inl (by decide)))).trans
      (stored_headers machine call done i hi)).trans (LeanFarms.ld_len loads (full i hi)).symm
  have pos : keyAt s (entry s 1) = p := call.pos.1
  have dest : keyAt s (entry s 3) = d := call.dest
  have pl : (chainAccount s c 1).len = 104 := by change (c (keyAt s (entry s 1))).len = _; rw [pos]; exact call.pos.2.2.1
  have dl : 165 ≤ (chainAccount s c 3).len.toNat := by
    change 165 ≤ (c (keyAt s (entry s 3))).len.toNat
    rw [dest]; exact (LeanFarms.Plain.le call.destToken.2.1).1
  have ps := LeanFarms.st_u64 store (full 1 (by decide)) 72 (by rw [len 1 (by decide),pl]; decide)
  have ds := LeanFarms.st_u64 store (full 3 (by decide)) 64 (by rw [len 3 (by decide)]; exact Nat.le_trans (by decide) dl)
  rw [pos,UInt64.add_assoc] at ps
  rw [dest,UInt64.add_assoc] at ds
  have zero := (far 1 (by decide) 160 (by decide) (Or.inl (by decide)) (Or.inl (by decide))).trans done.stakeZero
  have base := stake_suffix machine call done
  have pre := suffix_view (invocation_suffix x saved base) machine loads (i := 3) (full 3 (by decide)) (by decide)
  have bal := raw_balance pre dl
  have bal' : (x.cpiState.readU64 (x.account 3+88+64)).toNat = tokenAmount (chainAccount s c 3) := (congrArg UInt64.toNat (state_word x.cpiState _)).trans bal
  rw [UInt64.add_assoc] at bal'
  have b : tokenAmount (chainAccount s c 3) = tokenAmount (c d) := congrArg (fun k => tokenAmount (c k)) dest
  have received := effect.credit.trans (add_eq (bal'.trans b) (exit_amount s loads call))
  exact ⟨congrArg UInt64.toNat (ps.trans zero),(congrArg UInt64.toNat ds).trans received⟩
end FarmAudit.Principal
