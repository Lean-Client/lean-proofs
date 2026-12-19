import FarmAudit.OpenProbeSpills
namespace FarmAudit.Guard.Opening.Probe
open LeanSVM Spec Spec.Built FarmSafety Parser

theorem prepare (r : Nat → UInt64) (stack : r 10 = 0x200002000) (farm : r 6 = entry s 0)
    (reward : r 9 = entry s 3) (saved : Spills s t) :
    ∃ u, Run 33 ⟨r,1909,[f],t⟩ ⟨u,1942,[f],image t (callerWrites ⟨s,t⟩)⟩ ∧ CallRegs ⟨s,t⟩ u := by
  let ws0 : List StackWrite := []
  let p0 := Run.zero (Mach.mk r 1909 [f] t)
  let r1909 := set r 2 (0x200002000)
  have p1 : Run 1 _ ⟨r1909,1910,[f],image t ws0⟩ := p0.snoc (step_mov r _ _ 1909 2 (.reg 10) (0x200002000) lean_farms_1909 stack)
  let r1910 := set r1909 2 (0x200001f50)
  have p2 : Run 2 _ ⟨r1910,1911,[f],image t ws0⟩ := p1.snoc (addImm 1910 2 0xffffffffffffff50 (0x200001f50) r1909 _ _ lean_farms_1910 (address_add (0x200002000) _ _ (rfl) rfl))
  let ws1911 := .word 0x200001f50 (entry s 3) :: ws0
  have p3 : Run 3 _ ⟨r1910,1912,[f],image t ws1911⟩ := p2.snoc (step_store r1910 _ _ 1911 8 10 (.reg 9) 0xffffffffffffff50 0x200001f50 (entry s 3) lean_farms_1911 (address_add _ _ _ stack rfl) (reward))
  let r1912 := set r1910 0 (entry s 4)
  have p4 : Run 4 _ ⟨r1912,1913,[f],image t ws1911⟩ := p3.snoc (step_load r1910 _ _ 1912 8 0 10 0xffffffffffffff28 0x200001f28 (entry s 4) lean_farms_1912 (address_add _ _ _ stack rfl) ((image_word t 0x200001f28 ws1911 rfl).trans saved.mint))
  let ws1913 := .word 0x200001f58 (entry s 4) :: ws1911
  have p5 : Run 5 _ ⟨r1912,1914,[f],image t ws1913⟩ := p4.snoc (step_store r1912 _ _ 1913 8 10 (.reg 0) 0xffffffffffffff58 0x200001f58 (entry s 4) lean_farms_1913 (address_add _ _ _ stack rfl) (rfl))
  let r1914 := set r1912 0 (entry s 2)
  have p6 : Run 6 _ ⟨r1914,1915,[f],image t ws1913⟩ := p5.snoc (step_load r1912 _ _ 1914 8 0 10 0xffffffffffffff30 0x200001f30 (entry s 2) lean_farms_1914 (address_add _ _ _ stack rfl) ((image_word t 0x200001f30 ws1913 rfl).trans saved.source))
  let ws1915 := .word 0x200001f60 (entry s 2) :: ws1913
  have p7 : Run 7 _ ⟨r1914,1916,[f],image t ws1915⟩ := p6.snoc (step_store r1914 _ _ 1915 8 10 (.reg 0) 0xffffffffffffff60 0x200001f60 (entry s 2) lean_farms_1915 (address_add _ _ _ stack rfl) (rfl))
  let r1916 := set r1914 0 (entry s 5)
  have p8 : Run 8 _ ⟨r1916,1917,[f],image t ws1915⟩ := p7.snoc (step_load r1914 _ _ 1916 8 0 10 0xffffffffffffff40 0x200001f40 (entry s 5) lean_farms_1916 (address_add _ _ _ stack rfl) ((image_word t 0x200001f40 ws1915 rfl).trans saved.authority))
  let ws1917 := .word 0x200001f68 (entry s 5) :: ws1915
  have p9 : Run 9 _ ⟨r1916,1918,[f],image t ws1917⟩ := p8.snoc (step_store r1916 _ _ 1917 8 10 (.reg 0) 0xffffffffffffff68 0x200001f68 (entry s 5) lean_farms_1917 (address_add _ _ _ stack rfl) (rfl))
  let r1918 := set r1916 1 (0x200002000)
  have p10 : Run 10 _ ⟨r1918,1919,[f],image t ws1917⟩ := p9.snoc (step_mov r1916 _ _ 1918 1 (.reg 10) (0x200002000) lean_farms_1918 stack)
  let r1919 := set r1918 1 (0x200001f70)
  have p11 : Run 11 _ ⟨r1919,1920,[f],image t ws1917⟩ := p10.snoc (addImm 1919 1 0xffffffffffffff70 (0x200001f70) r1918 _ _ lean_farms_1919 (address_add (0x200002000) _ _ (rfl) rfl))
  let ws1920 := .four 0x200001f70 ((0x6d726166 : UInt64).toUInt32) :: ws1917
  have p12 : Run 12 _ ⟨r1919,1921,[f],image t ws1920⟩ := p11.snoc (step_store r1919 _ _ 1920 4 10 (.imm 0x6d726166) 0xffffffffffffff70 0x200001f70 (0x6d726166) lean_farms_1920 (address_add _ _ _ stack rfl) (rfl))
  let r1921 := set r1919 3 (0x200002000)
  have p13 : Run 13 _ ⟨r1921,1922,[f],image t ws1920⟩ := p12.snoc (step_mov r1919 _ _ 1921 3 (.reg 10) (0x200002000) lean_farms_1921 stack)
  let r1922 := set r1921 3 (0x200001f74)
  have p14 : Run 14 _ ⟨r1922,1923,[f],image t ws1920⟩ := p13.snoc (addImm 1922 3 0xffffffffffffff74 (0x200001f74) r1921 _ _ lean_farms_1922 (address_add (0x200002000) _ _ (rfl) rfl))
  let r1923 := set r1922 0 (bump s)
  have p15 : Run 15 _ ⟨r1923,1924,[f],image t ws1920⟩ := p14.snoc (step_load r1922 _ _ 1923 8 0 10 0xffffffffffffff20 0x200001f20 (bump s) lean_farms_1923 (address_add _ _ _ stack rfl) ((image_word t 0x200001f20 ws1920 rfl).trans saved.nonce))
  let ws1924 := .byte 0x200001f74 ((bump s : UInt64).toUInt8) :: ws1920
  have p16 : Run 16 _ ⟨r1923,1925,[f],image t ws1924⟩ := p15.snoc (step_store r1923 _ _ 1924 1 10 (.reg 0) 0xffffffffffffff74 0x200001f74 (bump s) lean_farms_1924 (address_add _ _ _ stack rfl) (rfl))
  let r1925 := set r1923 4 (0x200002000)
  have p17 : Run 17 _ ⟨r1925,1926,[f],image t ws1924⟩ := p16.snoc (step_mov r1923 _ _ 1925 4 (.reg 10) (0x200002000) lean_farms_1925 stack)
  let r1926 := set r1925 4 (0x200001f78)
  have p18 : Run 18 _ ⟨r1926,1927,[f],image t ws1924⟩ := p17.snoc (addImm 1926 4 0xffffffffffffff78 (0x200001f78) r1925 _ _ lean_farms_1926 (address_add (0x200002000) _ _ (rfl) rfl))
  let ws1927 := .word 0x200001f78 (0x200001f70) :: ws1924
  have p19 : Run 19 _ ⟨r1926,1928,[f],image t ws1927⟩ := p18.snoc (step_store r1926 _ _ 1927 8 10 (.reg 1) 0xffffffffffffff78 0x200001f78 (0x200001f70) lean_farms_1927 (address_add _ _ _ stack rfl) (rfl))
  let ws1928 := .word 0x200001f80 (4) :: ws1927
  have p20 : Run 20 _ ⟨r1926,1929,[f],image t ws1928⟩ := p19.snoc (step_store r1926 _ _ 1928 8 10 (.imm 4) 0xffffffffffffff80 0x200001f80 (4) lean_farms_1928 (address_add _ _ _ stack rfl) (rfl))
  let r1929 := set r1926 6 (entry s 0+8)
  have p21 : Run 21 _ ⟨r1929,1930,[f],image t ws1928⟩ := p20.snoc (addImm 1929 6 0x8 (entry s 0+8) r1926 _ _ lean_farms_1929 (address_add (entry s 0) _ _ (farm) rfl))
  let ws1930 := .word 0x200001f88 (entry s 0+8) :: ws1928
  have p22 : Run 22 _ ⟨r1929,1931,[f],image t ws1930⟩ := p21.snoc (step_store r1929 _ _ 1930 8 10 (.reg 6) 0xffffffffffffff88 0x200001f88 (entry s 0+8) lean_farms_1930 (address_add _ _ _ stack rfl) (rfl))
  let ws1931 := .word 0x200001f90 (32) :: ws1930
  have p23 : Run 23 _ ⟨r1929,1932,[f],image t ws1931⟩ := p22.snoc (step_store r1929 _ _ 1931 8 10 (.imm 32) 0xffffffffffffff90 0x200001f90 (32) lean_farms_1931 (address_add _ _ _ stack rfl) (rfl))
  let ws1932 := .word 0x200001f98 (0x200001f74) :: ws1931
  have p24 : Run 24 _ ⟨r1929,1933,[f],image t ws1932⟩ := p23.snoc (step_store r1929 _ _ 1932 8 10 (.reg 3) 0xffffffffffffff98 0x200001f98 (0x200001f74) lean_farms_1932 (address_add _ _ _ stack rfl) (rfl))
  let ws1933 := .word 0x200001fa0 (1) :: ws1932
  have p25 : Run 25 _ ⟨r1929,1934,[f],image t ws1933⟩ := p24.snoc (step_store r1929 _ _ 1933 8 10 (.imm 1) 0xffffffffffffffa0 0x200001fa0 (1) lean_farms_1933 (address_add _ _ _ stack rfl) (rfl))
  let r1934 := set r1929 1 (0x200002000)
  have p26 : Run 26 _ ⟨r1934,1935,[f],image t ws1933⟩ := p25.snoc (step_mov r1929 _ _ 1934 1 (.reg 10) (0x200002000) lean_farms_1934 stack)
  let r1935 := set r1934 1 (0x200001fa8)
  have p27 : Run 27 _ ⟨r1935,1936,[f],image t ws1933⟩ := p26.snoc (addImm 1935 1 0xffffffffffffffa8 (0x200001fa8) r1934 _ _ lean_farms_1935 (address_add (0x200002000) _ _ (rfl) rfl))
  let ws1936 := .word 0x200001fa8 (0x200001f78) :: ws1933
  have p28 : Run 28 _ ⟨r1935,1937,[f],image t ws1936⟩ := p27.snoc (step_store r1935 _ _ 1936 8 10 (.reg 4) 0xffffffffffffffa8 0x200001fa8 (0x200001f78) lean_farms_1936 (address_add _ _ _ stack rfl) (rfl))
  let ws1937 := .word 0x200001fb0 (3) :: ws1936
  have p29 : Run 29 _ ⟨r1935,1938,[f],image t ws1937⟩ := p28.snoc (step_store r1935 _ _ 1937 8 10 (.imm 3) 0xffffffffffffffb0 0x200001fb0 (3) lean_farms_1937 (address_add _ _ _ stack rfl) (rfl))
  let r1938 := set r1935 3 (0)
  have p30 : Run 30 _ ⟨r1938,1939,[f],image t ws1937⟩ := p29.snoc (step_mov r1935 _ _ 1938 3 (.imm 0) 0 lean_farms_1938 rfl)
  let r1939 := set r1938 4 (decimals s)
  have p31 : Run 31 _ ⟨r1939,1940,[f],image t ws1937⟩ := p30.snoc (step_load r1938 _ _ 1939 8 4 10 0xffffffffffffff08 0x200001f08 (decimals s) lean_farms_1939 (address_add _ _ _ stack rfl) ((image_word t 0x200001f08 ws1937 rfl).trans saved.precision))
  let r1940 := set r1939 5 (0x200001fa8)
  have p32 : Run 32 _ ⟨r1940,1941,[f],image t ws1937⟩ := p31.snoc (step_mov r1939 _ _ 1940 5 (.reg 1) (0x200001fa8) lean_farms_1940 rfl)
  let r1941 := set r1940 1 (entry s 6)
  have p33 : Run 33 _ ⟨r1941,1942,[f],image t ws1937⟩ := p32.snoc (step_load r1940 _ _ 1941 8 1 10 0xffffffffffffff38 0x200001f38 (entry s 6) lean_farms_1941 (address_add _ _ _ stack rfl) ((image_word t 0x200001f38 ws1937 rfl).trans saved.program))
  have eq : ws1937 = callerWrites ⟨s,t⟩ := by
    simp only [ws1937,ws1936,ws1933,ws1932,ws1931,ws1930,ws1928,ws1927,ws1924,ws1920,ws1917,ws1915,ws1913,ws1911,ws0,callerWrites,bump,Tx.bump,Tx.account,UInt8.toUInt8_toUInt64]
    rfl
  refine ⟨r1941,?_,⟨rfl,rfl,rfl,rfl,rfl,stack⟩⟩
  rw [← eq]
  exact p33
end FarmAudit.Guard.Opening.Probe
