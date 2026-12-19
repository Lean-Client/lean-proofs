import FarmAudit.TokenEffects
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

theorem packet_effect (x : ExitPacket) (t after : SvmState) (ix : CpiInvocation)
    (machine : Machine x.initial pid) (loads : Loads c x.initial)
    (call : ExitCall LeanFarms.adapter pid c x.initial p d)
    (base : SuffixAgrees x.initial x.base) (suf : SuffixAgrees x.initial t)
    (hh : t.cpiHandler = x.initial.cpiHandler)
    (invoke : sysInvokeSignedC 0x200002ea8 0x200002f10 4 0x200001ff0 1 t = .ok 0 after)
    (args : ix = decodeCpiInvocation t.mem 0x200002ea8 0x200002f10 4 0x200001ff0 1)
    (shape : ix = ⟨x.account 7+8,0x200002ed0,4,0x200002ff0,10,exitInfos x,0x200001ff0,1⟩)
    (key : Kit.bytesAt t.mem (x.account 7+8) 32 = keyAt x.initial (x.account 7))
    (op : t.mem ix.dataPtr = 12) (amt : t.readU64 (ix.dataPtr+1) = x.amount) :
    TransferEffect t after (x.account 4+152) (x.account 3+152) x.amount := by
  let prog := (c (vaultOf c p)).owner
  let mint := viewInfo x 5 0x200002f48
  have ev := account_evidence x machine loads call base t suf
  obtain ⟨ms,ml,_⟩ := ev 5 (by decide) (by decide) 0x200002f48 (by decide)
  have id : chainAccount x.initial c 5 = c (tokenMint (c (vaultOf c p))) := congrArg c call.mint
  rw [id] at ms ml
  have mi : MintInfo prog t.mem mint := mint_from_view ms ml rfl rfl call.mintLive.1 call.mintLive.2.1 call.mintLive.2.2
  have sz (j : Nat) (h : j < 8) (lo : 2 ≤ j) (ip : UInt64) : (viewInfo x j ip).dataLen ≤ 10485760 := by
    change x.base.readU64 (x.account j + 80) ≤ _
    rw [suffix_len base machine (call.full j h) lo]
    exact UInt64.le_iff_toNat_le.mpr (LeanFarms.entry_len machine.laid (call.full j h))
  have h := transfer_effect ix (viewInfo x 4 0x200002f10) mint (viewInfo x 3 0x200002f80)
    (viewInfo x 6 0x200002fb8) prog (by rw [hh]; exact machine.token) (by rw [hh]; exact machine.token2022)
    invoke args (by rw [shape]; exact key.trans call.token) mi (by rw [shape]) op (by rw [shape]; rfl)
    (balances_apart machine (call.full 3 (by decide)) (call.full 4 (by decide)))
    ⟨sz 4 (by decide) (by decide) _,sz 3 (by decide) (by decide) _⟩
  change TransferEffect t after (x.account 4+88+64) (x.account 3+88+64) _ at h
  rw [amt,UInt64.add_assoc,UInt64.add_assoc] at h
  exact h

theorem exit_effect (machine : Machine s pid) (loads : Loads c s)
    (call : ExitCall LeanFarms.adapter pid c s p d) (inv : LeanFarms.Inv pid c)
    (live : TransferCheckedLive s.cpiHandler (Signed s) pid) :
    ∃ n e r fs, let x : ExitPacket := ⟨s,e⟩
      StakeWritten s ⟨r,552,fs,e⟩ ∧ SavedPacket x ∧
      TransferEffect x.cpiState x.afterCpi (x.account 4+152) (x.account 3+152) x.amount ∧
      run lean_farms n (start lean_farms s) = some (.exit 0 x.afterCpi) := by
  obtain ⟨n,e,r,fs,done,saved,hh,ok,path⟩ := exit_accepts machine loads call inv live
  let x : ExitPacket := ⟨s,e⟩
  have invoke := invoke_outcome x
  change x.response.1 = 0 at ok
  rw [ok] at invoke
  obtain ⟨_,op,amt,_⟩ := decoded_payload x
  have base := stake_suffix machine call done
  have effect := packet_effect x x.cpiState x.afterCpi x.invocation machine loads call base
    (invocation_suffix x saved base) hh invoke rfl (decoded_instruction x) (packet_key machine call done 7 (by decide)) op amt
  exact ⟨n,e,r,fs,done,saved,effect,path⟩
end FarmAudit
