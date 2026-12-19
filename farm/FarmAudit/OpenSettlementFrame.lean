import FarmAudit.OpenAccountFrame
import FarmAudit.OpenSettlement
namespace FarmAudit.Guard.Opening
open LeanSVM Spec Spec.Built FarmSafety Parser LeanFarms

theorem settled_open (hm : Machine s pid) (ld : Loads c s) (st : Stores c s after c')
    (tag : s.mem (dataPtr s) = 0) (ok : (ofBuild lean_farms).run s after) :
    CheckedOpen pid s c ∧ Settlement pid s c c' ∧
    ∀ k, k ≠ keyAt s (entry s 0) → k ≠ keyAt s (entry s 2) → k ≠ keyAt s (entry s 3) →
      (c' k).Same (c k) := by
  obtain ⟨ck,h⟩ := open_funded_from_entry hm ld tag ok
  have full := (classify_success s hm.laid ok).1
  refine ⟨ck,settle hm full ld st ck h,?_⟩
  obtain ⟨_,_,_,_,_,e,f,r,v⟩ := h
  exact other_accounts hm full ld st v (returned hm full ld ck v)
end FarmAudit.Guard.Opening
