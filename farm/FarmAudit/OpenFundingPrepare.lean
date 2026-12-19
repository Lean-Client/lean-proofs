import FarmAudit.OpenFundingEnterTransfer
namespace FarmAudit.Guard.Opening.Funding
open LeanSVM Spec Spec.Built FarmSafety Parser

abbrev packet (s e : SvmState) : Tx := ⟨s,initialized s e⟩

structure CallerSpills (s t : SvmState) : Prop where
  source : t.readU64 0x200001f30 = entry s 2
  mint : t.readU64 0x200001f28 = entry s 4
  payer : t.readU64 0x200001f48 = entry s 1
  token : t.readU64 0x200001f38 = entry s 6
  dec : t.readU64 0x200001f08 = decimals s

theorem spills (saved : Saved .openFarm s e a b c d) : CallerSpills s (initialized s e) := by
  obtain ⟨_,_,_,payer,source,mint,_,token,_⟩ := saved
  constructor
  · exact (image_word (withClock s e) 0x200001f30 (recordWrites s) rfl).trans ((image_word (parameters s e) 0x200001f30 (clockWrites _) rfl).trans ((image_word e 0x200001f30 (scheduleWrites s) rfl).trans source))
  · exact (image_word (withClock s e) 0x200001f28 (recordWrites s) rfl).trans ((image_word (parameters s e) 0x200001f28 (clockWrites _) rfl).trans ((image_word e 0x200001f28 (scheduleWrites s) rfl).trans mint))
  · exact (image_word (withClock s e) 0x200001f48 (recordWrites s) rfl).trans ((image_word (parameters s e) 0x200001f48 (clockWrites _) rfl).trans ((image_word e 0x200001f48 (scheduleWrites s) rfl).trans payer))
  · exact (image_word (withClock s e) 0x200001f38 (recordWrites s) rfl).trans ((image_word (parameters s e) 0x200001f38 (clockWrites _) rfl).trans ((image_word e 0x200001f38 (scheduleWrites s) rfl).trans token))
  · exact (image_word (withClock s e) 0x200001f08 (recordWrites s) rfl).trans ((image_word (parameters s e) 0x200001f08 (clockWrites _) rfl).trans (image_word e 0x200001f08 (scheduleWrites s) rfl))

theorem prepare (r : Nat → UInt64) (h : AfterRecord s r)
    (sp : CallerSpills s t) :
    ∃ u, Run 12 ⟨r,1894,[f],t⟩
      ⟨u,1906,[f],image (t) (callerWrites (Tx.mk s t))⟩ ∧
      CallRegs (Tx.mk s t) u ∧ u 6 = entry s 0 ∧ u 9 = entry s 3 := by
  let p0 := Run.zero (Mach.mk r 1894 [f] t)
  let ws0 : List StackWrite := []
  let u1894 := set r 2 (0x200002000)
  have p1 : Run 1 _ ⟨u1894,1895,[f],image t ws0⟩ := p0.snoc (step_mov _ _ _ _ 2 (.reg 10) 0x200002000 lean_farms_1894 h.stack)
  let u1895 := set u1894 2 (0x200001fb8)
  have p2 : Run 2 _ ⟨u1895,1896,[f],image t ws0⟩ := p1.snoc (addImm 1895 2 0xffffffffffffffb8 0x200001fb8 u1894 [f] t lean_farms_1895 (address_add (0x200002000) _ _ (show u1894 2 = 0x200002000 from rfl) (by decide)))
  let u1896 := set u1895 0 (entry s 2)
  have p3 : Run 3 _ ⟨u1896,1897,[f],image t ws0⟩ := p2.snoc (step_load _ _ _ _ _ 0 10 0xffffffffffffff30 0x200001f30 (entry s 2) lean_farms_1896 (address_add _ _ _ h.stack rfl) ((image_word t 0x200001f30 ws0 rfl).trans sp.source))
  let ws1897 := .word 0x200001fb8 (entry s 2) :: ws0
  have p4 : Run 4 _ ⟨u1896,1898,[f],image t ws1897⟩ := p3.snoc (step_store _ _ _ _ _ _ (.reg 0) 0xffffffffffffffb8 0x200001fb8 (entry s 2) lean_farms_1897 (address_add _ _ _ h.stack rfl) (rfl))
  let u1898 := set u1896 0 (entry s 4)
  have p5 : Run 5 _ ⟨u1898,1899,[f],image t ws1897⟩ := p4.snoc (step_load _ _ _ _ _ 0 10 0xffffffffffffff28 0x200001f28 (entry s 4) lean_farms_1898 (address_add _ _ _ h.stack rfl) ((image_word t 0x200001f28 ws1897 rfl).trans sp.mint))
  let ws1899 := .word 0x200001fc0 (entry s 4) :: ws1897
  have p6 : Run 6 _ ⟨u1898,1900,[f],image t ws1899⟩ := p5.snoc (step_store _ _ _ _ _ _ (.reg 0) 0xffffffffffffffc0 0x200001fc0 (entry s 4) lean_farms_1899 (address_add _ _ _ h.stack rfl) (rfl))
  let ws1900 := .word 0x200001fc8 (entry s 3) :: ws1899
  have p7 : Run 7 _ ⟨u1898,1901,[f],image t ws1900⟩ := p6.snoc (step_store _ _ _ _ _ _ (.reg 9) 0xffffffffffffffc8 0x200001fc8 (entry s 3) lean_farms_1900 (address_add _ _ _ h.stack rfl) (h.reward))
  let u1901 := set u1898 0 (entry s 1)
  have p8 : Run 8 _ ⟨u1901,1902,[f],image t ws1900⟩ := p7.snoc (step_load _ _ _ _ _ 0 10 0xffffffffffffff48 0x200001f48 (entry s 1) lean_farms_1901 (address_add _ _ _ h.stack rfl) ((image_word t 0x200001f48 ws1900 rfl).trans sp.payer))
  let ws1902 := .word 0x200001fd0 (entry s 1) :: ws1900
  have p9 : Run 9 _ ⟨u1901,1903,[f],image t ws1902⟩ := p8.snoc (step_store _ _ _ _ _ _ (.reg 0) 0xffffffffffffffd0 0x200001fd0 (entry s 1) lean_farms_1902 (address_add _ _ _ h.stack rfl) (rfl))
  let u1903 := set u1901 1 (entry s 6)
  have p10 : Run 10 _ ⟨u1903,1904,[f],image t ws1902⟩ := p9.snoc (step_load _ _ _ _ _ 1 10 0xffffffffffffff38 0x200001f38 (entry s 6) lean_farms_1903 (address_add _ _ _ h.stack rfl) ((image_word t 0x200001f38 ws1902 rfl).trans sp.token))
  let u1904 := set u1903 4 (decimals s)
  have p11 : Run 11 _ ⟨u1904,1905,[f],image t ws1902⟩ := p10.snoc (step_load _ _ _ _ _ 4 10 0xffffffffffffff08 0x200001f08 (decimals s) lean_farms_1904 (address_add _ _ _ h.stack rfl) ((image_word t 0x200001f08 ws1902 rfl).trans sp.dec))
  let u1905 := set u1904 5 (0)
  have p12 : Run 12 _ ⟨u1905,1906,[f],image t ws1902⟩ := p11.snoc (step_mov _ _ _ _ 5 (.imm 0) 0 lean_farms_1905 rfl)
  exact ⟨_,p12,⟨rfl,rfl,h.amount,rfl,rfl,h.stack⟩,h.farm,h.reward⟩

end FarmAudit.Guard.Opening.Funding
