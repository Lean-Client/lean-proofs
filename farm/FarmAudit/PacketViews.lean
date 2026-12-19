import FarmAudit.HandlerIdentity
namespace FarmAudit
open LeanSVM Spec Spec.Built FarmSafety

abbrev chainAccount (s : SvmState) (c : Chain) (i : Nat) := c (keyAt s (entry s i))

/-- All four token CPI accounts follow both stake words in the serialized input. -/
def SuffixAgrees (s t : SvmState) : Prop :=
  ∀ a : UInt64, (entry s 2).toNat ≤ a.toNat → t.mem a = s.mem a

theorem stake_suffix (machine : Machine s pid) (call : ExitCall LeanFarms.adapter pid c s p d)
    (done : StakeWritten s m) : SuffixAgrees s m.env := by
  obtain ⟨e,agree,_,_,_,effect⟩ := done.saved
  have full : ∀ i < 8, Full s i := call.full
  have region (i : Nat) (h : i < 8) : InRegion (entry s i) := (machine.laid.2 i (Nat.le_of_lt (full i h).1)).1
  intro a ha
  have apart (i : Nat) (h : i < 2) (off : UInt64) (small : off.toNat ≤ 224) : Far a 1 (entry s i + off) 8 := by
    have gap := LeanFarms.entry_apart machine.laid (i := i) (j := 2) h (Nat.le_of_lt (full 2 (by decide)).1) (full i (by omega))
    obtain ⟨_,up⟩ := region i (by omega)
    have lim := a.toNat_lt
    unfold Far
    rw [UInt64.toNat_add]
    exact ⟨Or.inr (by omega),by omega,by omega⟩
  change m.env.readU8 a = _
  rw [effect,r8_w64_far (apart 1 (by decide) 160 (by decide)),r8_w64_far (apart 0 (by decide) 224 (by decide))]
  exact agree _ (Nat.le_trans (region 2 (by decide)).1 ha)

theorem invocation_suffix (x : ExitPacket) (saved : SavedPacket x) (base : SuffixAgrees x.initial x.base) :
    SuffixAgrees x.initial x.cpiState := by
  intro a ha
  exact (image_agrees x.base (writesInvokeFrame x) rfl a (Nat.le_trans (saved.region 2 (by decide)).1 ha)).trans (base a ha)

theorem suffix_at (h : SuffixAgrees s t) (machine : Machine s pid) (full : Full s i) (hi : 2 ≤ i)
    (o : UInt64) (small : o.toNat ≤ 10486000) :
    t.mem (entry s i + o) = s.mem (entry s i + o) := by
  have rg : InRegion (entry s i) := (machine.laid.2 i (Nat.le_of_lt full.1)).1
  have mono := LeanFarms.entry_mono machine.laid (i := 2) i hi (Nat.le_of_lt full.1)
  obtain ⟨_,up⟩ := rg
  apply h
  rw [UInt64.toNat_add]; omega

theorem suffix_len (h : SuffixAgrees s t) (machine : Machine s pid) (full : Full s i) (hi : 2 ≤ i) :
    t.readU64 (entry s i+80) = s.readU64 (entry s i+80) := by
  apply Kit.readU64_congr
  intro k hk
  rw [UInt64.add_assoc]
  apply suffix_at h machine full hi
  have hk' := UInt64.lt_iff_toNat_lt.mp hk
  change k.toNat < 8 at hk'
  rw [UInt64.toNat_add]; change (80+k.toNat) % _ ≤ _; omega

theorem suffix_view (h : SuffixAgrees s t) (machine : Machine s pid) (loads : Loads c s)
    (full : Full s i) (hi : 2 ≤ i) :
    (chainAccount s c i).Same (view t (entry s i)) := by
  apply (loads i full).trans
  refine ⟨?_,(suffix_len h machine full hi).symm,?_⟩
  · apply LeanFarms.bytesAt_eq_iff.mpr
    intro j hj
    rw [UInt64.add_assoc]
    apply Eq.symm
    apply suffix_at h machine full hi
    rw [UInt64.toNat_add,UInt64.toNat_ofNat']; change (40 + _ % _) % _ ≤ _; omega
  · intro j hj
    change j < s.readU64 (entry s i + 80) at hj
    have len := LeanFarms.entry_len machine.laid full
    have lt := UInt64.lt_iff_toNat_lt.mp hj
    change s.mem (entry s i + 88 + j) = t.mem _
    rw [UInt64.add_assoc]
    apply Eq.symm
    apply suffix_at h machine full hi
    rw [UInt64.toNat_add]; change (88+j.toNat) % _ ≤ _; omega
end FarmAudit
