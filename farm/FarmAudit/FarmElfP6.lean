import FarmAudit.FarmElfSteps
namespace FarmAudit
open LeanSVM Spec Spec.Built Kit FarmSafety LeanFarms Guard Parser

theorem elf_p6 : P6 (ofBuild lean_farms) adapter := by
  intro pid c c' sg slot _ hs k
  obtain ⟨s,after,hm,_,_,ld,_,ok,st,lam⟩ := hs
  obtain ⟨hF,op,wire,len,_,_,path,abi,tail⟩ := classify_success s hm.laid ok
  have fr : ∃ ws, LeanFarms.Frame s after 0x400000000 ws ∧ ∀ w ∈ ws, InData s w := by
    cases op with
    | openFarm =>
      obtain ⟨ck,_,_,_,_,_,e,f,r,v⟩ := Opening.open_funded_from_entry hm ld wire ok
      exact ⟨_,Opening.return_frame v (Opening.returned hm hF ld ck v),by unfold Opening.openWrites; indata⟩
    | stake =>
      obtain ⟨e,k,fresh,z,due,p⟩ := Staking.paid_from_entry hm ld wire ok
      let x : Staking.Ledger := ⟨s,e,k,fresh,z,due⟩
      have hf := Staking.paid_frame x hm hF p
      change LeanFarms.Frame s after 0x400000000 (Staking.recordRanges s ++ [(entry s 3+152,8),(entry s 4+152,8)]) at hf
      simp only [Staking.recordRanges,List.cons_append,List.nil_append] at hf
      exact ⟨_,hf,by indata⟩
    | claim =>
      have hf := Pay.Invoke.claim_frame hm ld wire ok
      simp only [Pay.Invoke.ledgerRanges,List.cons_append,List.nil_append] at hf
      exact ⟨_,hf,by indata⟩
    | exit =>
      obtain ⟨facts,id⟩ := advance_identity (Or.inr rfl) hm ld hF len path abi tail
      have hf := (Exit.exit_evidence hm ld hF facts id).delta.frame
      exact ⟨_,hf,by unfold exitWrites; indata⟩
  obtain ⟨ws,hf,hw⟩ := fr
  by_cases mentioned : ∃ i, Full s i ∧ keyAt s (entry s i) = k
  · obtain ⟨i,hi,rfl⟩ := mentioned
    obtain ⟨h72,h40,h80⟩ := header_same hm.laid (by decide : (0x400000000 : UInt64).toNat ≤ 0x400000000) hf hw hi
    exact ⟨by rw [(lam i hi).2,(lam i hi).1,h72],by rw [st_owner st hi,ld_owner ld hi,h40],
      by rw [st_len st hi,ld_len ld hi,h80]⟩
  · rw [st.2 k (fun i hi e => mentioned ⟨i,hi,e⟩)]; exact ⟨rfl,rfl,rfl⟩
end FarmAudit
