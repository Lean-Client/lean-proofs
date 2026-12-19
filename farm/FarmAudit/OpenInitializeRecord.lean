import FarmAudit.OpenRecordMemory
namespace FarmAudit.Guard.Opening
open LeanSVM Spec Spec.Built FarmSafety Parser

def recordWrites (s : SvmState) : List StackWrite :=
  [.word (entry s 0 + 232) (0),
   .word (entry s 0 + 224) (0),
   .word (entry s 0 + 216) (0),
   .word (entry s 0 + 208) (0),
   .word (entry s 0 + 200) (begins s),
   .word (entry s 0 + 192) (0),
   .word (entry s 0 + 184) (ends s),
   .word (entry s 0 + 176) (begins s),
   .word (entry s 0 + 168) (rate s),
   .word (entry s 0 + 160) (keyWord s 3 32),
   .word (entry s 0 + 152) (keyWord s 3 24),
   .word (entry s 0 + 144) (keyWord s 3 16),
   .word (entry s 0 + 136) (keyWord s 3 8),
   .word (entry s 0 + 128) (keyWord s 7 32),
   .word (entry s 0 + 120) (keyWord s 7 24),
   .word (entry s 0 + 112) (keyWord s 7 16),
   .word (entry s 0 + 104) (keyWord s 7 8),
   .word (entry s 0 + 96) (bump s),
   .word (entry s 0 + 88) (0x3130304d5241464c)]

abbrev initialized (s e : SvmState) := image (withClock s e) (recordWrites s)

structure AfterRecord (s : SvmState) (u : Nat → UInt64) : Prop where
  farm : u 6 = entry s 0
  reward : u 9 = entry s 3
  amount : u 3 = product s
  stack : u 10 = 0x200002000

theorem initialize_record (hm : Machine s pid) (full : ∀ i < 8, Full s i) (ag : InputAgrees s e)
    (r : Nat → UInt64) (args : AtWrite s r) :
    ∃ u, Run 32 ⟨r,1861,[f],withClock s e⟩ ⟨u,1894,[f],initialized s e⟩ ∧ AfterRecord s u := by
  let ws0 : List StackWrite := []
  let p0 := Run.zero (Mach.mk r 1861 [f] (withClock s e))
  let r1861 := set r 5 0x3130304d5241464c
  have p1 : Run 1 _ ⟨r1861,1863,[f],image (withClock s e) ws0⟩ := p0.snoc (lddw_reg _ _ _ _ _ _ lean_farms_1861)
  let ws1863 := .word (entry s 0 + 88) (0x3130304d5241464c) :: ws0
  have p2 : Run 2 _ ⟨r1861,1864,[f],image (withClock s e) ws1863⟩ := p1.snoc (step_store _ _ _ _ _ _ (.reg 5) 88 (entry s 0 + 88) (0x3130304d5241464c) lean_farms_1863 (congrArg (· + 88) args.farm) (rfl))
  let r1864 := set r1861 5 (bump s)
  have p3 : Run 3 _ ⟨r1864,1865,[f],image (withClock s e) ws1863⟩ := p2.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff20 0x200001f20 (bump s) lean_farms_1864 (address_add _ _ _ args.stack rfl) ((image_word (withClock s e) 0x200001f20 ws1863 rfl).trans ((image_word (parameters s e) 0x200001f20 (clockWrites _) rfl).trans (image_word e _ (scheduleWrites s) rfl))))
  let ws1865 := .word (entry s 0 + 96) (bump s) :: ws1863
  have p4 : Run 4 _ ⟨r1864,1866,[f],image (withClock s e) ws1865⟩ := p3.snoc (step_store _ _ _ _ _ _ (.reg 5) 96 (entry s 0 + 96) (bump s) lean_farms_1865 (congrArg (· + 96) args.farm) (rfl))
  let r1866 := set r1864 1 (keyWord s 7 8)
  have p5 : Run 5 _ ⟨r1866,1867,[f],image (withClock s e) ws1865⟩ := p4.snoc (step_load _ _ _ _ _ 1 8 8 (entry s 7 + 8) (keyWord s 7 8) lean_farms_1866 (congrArg (· + 8) args.stake) (vault_read hm full ag 7 (by decide) (by decide) 8 (by decide) ws1865 rfl))
  let r1867 := set r1866 2 (keyWord s 7 16)
  have p6 : Run 6 _ ⟨r1867,1868,[f],image (withClock s e) ws1865⟩ := p5.snoc (step_load _ _ _ _ _ 2 8 16 (entry s 7 + 16) (keyWord s 7 16) lean_farms_1867 (congrArg (· + 16) args.stake) (vault_read hm full ag 7 (by decide) (by decide) 16 (by decide) ws1865 rfl))
  let r1868 := set r1867 4 (keyWord s 7 24)
  have p7 : Run 7 _ ⟨r1868,1869,[f],image (withClock s e) ws1865⟩ := p6.snoc (step_load _ _ _ _ _ 4 8 24 (entry s 7 + 24) (keyWord s 7 24) lean_farms_1868 (congrArg (· + 24) args.stake) (vault_read hm full ag 7 (by decide) (by decide) 24 (by decide) ws1865 rfl))
  let r1869 := set r1868 8 (keyWord s 7 32)
  have p8 : Run 8 _ ⟨r1869,1870,[f],image (withClock s e) ws1865⟩ := p7.snoc (step_load _ _ _ _ _ 8 8 32 (entry s 7 + 32) (keyWord s 7 32) lean_farms_1869 (congrArg (· + 32) args.stake) (vault_read hm full ag 7 (by decide) (by decide) 32 (by decide) ws1865 rfl))
  let ws1870 := .word (entry s 0 + 104) (keyWord s 7 8) :: ws1865
  have p9 : Run 9 _ ⟨r1869,1871,[f],image (withClock s e) ws1870⟩ := p8.snoc (step_store _ _ _ _ _ _ (.reg 1) 104 (entry s 0 + 104) (keyWord s 7 8) lean_farms_1870 (congrArg (· + 104) args.farm) (rfl))
  let ws1871 := .word (entry s 0 + 112) (keyWord s 7 16) :: ws1870
  have p10 : Run 10 _ ⟨r1869,1872,[f],image (withClock s e) ws1871⟩ := p9.snoc (step_store _ _ _ _ _ _ (.reg 2) 112 (entry s 0 + 112) (keyWord s 7 16) lean_farms_1871 (congrArg (· + 112) args.farm) (rfl))
  let ws1872 := .word (entry s 0 + 120) (keyWord s 7 24) :: ws1871
  have p11 : Run 11 _ ⟨r1869,1873,[f],image (withClock s e) ws1872⟩ := p10.snoc (step_store _ _ _ _ _ _ (.reg 4) 120 (entry s 0 + 120) (keyWord s 7 24) lean_farms_1872 (congrArg (· + 120) args.farm) (rfl))
  let ws1873 := .word (entry s 0 + 128) (keyWord s 7 32) :: ws1872
  have p12 : Run 12 _ ⟨r1869,1874,[f],image (withClock s e) ws1873⟩ := p11.snoc (step_store _ _ _ _ _ _ (.reg 8) 128 (entry s 0 + 128) (keyWord s 7 32) lean_farms_1873 (congrArg (· + 128) args.farm) (rfl))
  let r1874 := set r1869 1 (keyWord s 3 8)
  have p13 : Run 13 _ ⟨r1874,1875,[f],image (withClock s e) ws1873⟩ := p12.snoc (step_load _ _ _ _ _ 1 9 8 (entry s 3 + 8) (keyWord s 3 8) lean_farms_1874 (congrArg (· + 8) args.reward) (vault_read hm full ag 3 (by decide) (by decide) 8 (by decide) ws1873 rfl))
  let r1875 := set r1874 2 (keyWord s 3 16)
  have p14 : Run 14 _ ⟨r1875,1876,[f],image (withClock s e) ws1873⟩ := p13.snoc (step_load _ _ _ _ _ 2 9 16 (entry s 3 + 16) (keyWord s 3 16) lean_farms_1875 (congrArg (· + 16) args.reward) (vault_read hm full ag 3 (by decide) (by decide) 16 (by decide) ws1873 rfl))
  let r1876 := set r1875 4 (keyWord s 3 24)
  have p15 : Run 15 _ ⟨r1876,1877,[f],image (withClock s e) ws1873⟩ := p14.snoc (step_load _ _ _ _ _ 4 9 24 (entry s 3 + 24) (keyWord s 3 24) lean_farms_1876 (congrArg (· + 24) args.reward) (vault_read hm full ag 3 (by decide) (by decide) 24 (by decide) ws1873 rfl))
  let r1877 := set r1876 8 (keyWord s 3 32)
  have p16 : Run 16 _ ⟨r1877,1878,[f],image (withClock s e) ws1873⟩ := p15.snoc (step_load _ _ _ _ _ 8 9 32 (entry s 3 + 32) (keyWord s 3 32) lean_farms_1877 (congrArg (· + 32) args.reward) (vault_read hm full ag 3 (by decide) (by decide) 32 (by decide) ws1873 rfl))
  let ws1878 := .word (entry s 0 + 136) (keyWord s 3 8) :: ws1873
  have p17 : Run 17 _ ⟨r1877,1879,[f],image (withClock s e) ws1878⟩ := p16.snoc (step_store _ _ _ _ _ _ (.reg 1) 136 (entry s 0 + 136) (keyWord s 3 8) lean_farms_1878 (congrArg (· + 136) args.farm) (rfl))
  let ws1879 := .word (entry s 0 + 144) (keyWord s 3 16) :: ws1878
  have p18 : Run 18 _ ⟨r1877,1880,[f],image (withClock s e) ws1879⟩ := p17.snoc (step_store _ _ _ _ _ _ (.reg 2) 144 (entry s 0 + 144) (keyWord s 3 16) lean_farms_1879 (congrArg (· + 144) args.farm) (rfl))
  let ws1880 := .word (entry s 0 + 152) (keyWord s 3 24) :: ws1879
  have p19 : Run 19 _ ⟨r1877,1881,[f],image (withClock s e) ws1880⟩ := p18.snoc (step_store _ _ _ _ _ _ (.reg 4) 152 (entry s 0 + 152) (keyWord s 3 24) lean_farms_1880 (congrArg (· + 152) args.farm) (rfl))
  let ws1881 := .word (entry s 0 + 160) (keyWord s 3 32) :: ws1880
  have p20 : Run 20 _ ⟨r1877,1882,[f],image (withClock s e) ws1881⟩ := p19.snoc (step_store _ _ _ _ _ _ (.reg 8) 160 (entry s 0 + 160) (keyWord s 3 32) lean_farms_1881 (congrArg (· + 160) args.farm) (rfl))
  let ws1882 := .word (entry s 0 + 168) (rate s) :: ws1881
  have p21 : Run 21 _ ⟨r1877,1883,[f],image (withClock s e) ws1882⟩ := p20.snoc (step_store _ _ _ _ _ _ (.reg 7) 168 (entry s 0 + 168) (rate s) lean_farms_1882 (congrArg (· + 168) args.farm) (args.rateWord))
  let r1883 := set r1877 5 (begins s)
  have p22 : Run 22 _ ⟨r1883,1884,[f],image (withClock s e) ws1882⟩ := p21.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff10 0x200001f10 (begins s) lean_farms_1883 (address_add _ _ _ args.stack rfl) ((image_word (withClock s e) 0x200001f10 ws1882 rfl).trans ((image_word (parameters s e) 0x200001f10 (clockWrites _) rfl).trans (image_word e _ (scheduleWrites s) rfl))))
  let ws1884 := .word (entry s 0 + 176) (begins s) :: ws1882
  have p23 : Run 23 _ ⟨r1883,1885,[f],image (withClock s e) ws1884⟩ := p22.snoc (step_store _ _ _ _ _ _ (.reg 5) 176 (entry s 0 + 176) (begins s) lean_farms_1884 (congrArg (· + 176) args.farm) (rfl))
  let r1885 := set r1883 5 (ends s)
  have p24 : Run 24 _ ⟨r1885,1886,[f],image (withClock s e) ws1884⟩ := p23.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff18 0x200001f18 (ends s) lean_farms_1885 (address_add _ _ _ args.stack rfl) ((image_word (withClock s e) 0x200001f18 ws1884 rfl).trans ((image_word (parameters s e) 0x200001f18 (clockWrites _) rfl).trans (image_word e _ (scheduleWrites s) rfl))))
  let ws1886 := .word (entry s 0 + 184) (ends s) :: ws1884
  have p25 : Run 25 _ ⟨r1885,1887,[f],image (withClock s e) ws1886⟩ := p24.snoc (step_store _ _ _ _ _ _ (.reg 5) 184 (entry s 0 + 184) (ends s) lean_farms_1886 (congrArg (· + 184) args.farm) (rfl))
  let ws1887 := .word (entry s 0 + 192) (0) :: ws1886
  have p26 : Run 26 _ ⟨r1885,1888,[f],image (withClock s e) ws1887⟩ := p25.snoc (step_store _ _ _ _ _ _ (.imm 0) 192 (entry s 0 + 192) (0) lean_farms_1887 (congrArg (· + 192) args.farm) (rfl))
  let r1888 := set r1885 5 (begins s)
  have p27 : Run 27 _ ⟨r1888,1889,[f],image (withClock s e) ws1887⟩ := p26.snoc (step_load _ _ _ _ _ 5 10 0xffffffffffffff10 0x200001f10 (begins s) lean_farms_1888 (address_add _ _ _ args.stack rfl) ((image_word (withClock s e) 0x200001f10 ws1887 rfl).trans ((image_word (parameters s e) 0x200001f10 (clockWrites _) rfl).trans (image_word e _ (scheduleWrites s) rfl))))
  let ws1889 := .word (entry s 0 + 200) (begins s) :: ws1887
  have p28 : Run 28 _ ⟨r1888,1890,[f],image (withClock s e) ws1889⟩ := p27.snoc (step_store _ _ _ _ _ _ (.reg 5) 200 (entry s 0 + 200) (begins s) lean_farms_1889 (congrArg (· + 200) args.farm) (rfl))
  let ws1890 := .word (entry s 0 + 208) (0) :: ws1889
  have p29 : Run 29 _ ⟨r1888,1891,[f],image (withClock s e) ws1890⟩ := p28.snoc (step_store _ _ _ _ _ _ (.imm 0) 208 (entry s 0 + 208) (0) lean_farms_1890 (congrArg (· + 208) args.farm) (rfl))
  let ws1891 := .word (entry s 0 + 216) (0) :: ws1890
  have p30 : Run 30 _ ⟨r1888,1892,[f],image (withClock s e) ws1891⟩ := p29.snoc (step_store _ _ _ _ _ _ (.imm 0) 216 (entry s 0 + 216) (0) lean_farms_1891 (congrArg (· + 216) args.farm) (rfl))
  let ws1892 := .word (entry s 0 + 224) (0) :: ws1891
  have p31 : Run 31 _ ⟨r1888,1893,[f],image (withClock s e) ws1892⟩ := p30.snoc (step_store _ _ _ _ _ _ (.imm 0) 224 (entry s 0 + 224) (0) lean_farms_1892 (congrArg (· + 224) args.farm) (rfl))
  let ws1893 := .word (entry s 0 + 232) (0) :: ws1892
  have p32 : Run 32 _ ⟨r1888,1894,[f],image (withClock s e) ws1893⟩ := p31.snoc (step_store _ _ _ _ _ _ (.imm 0) 232 (entry s 0 + 232) (0) lean_farms_1893 (congrArg (· + 232) args.farm) (rfl))
  exact ⟨r1888,p32,args.farm,args.reward,args.budget,args.stack⟩

end FarmAudit.Guard.Opening
