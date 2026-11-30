import PEqualNP.Research.L_meta_8101.L_meta_8101_P16Filters
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16TagBank
namespace Cached8101.Cross.BlockBudget.Filter16
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1000000
theorem physical {K f S c k a b q D} (C:State K f S c k a b 2 q 0 D)
    (R:ProfileRoute K f c) (F:FreeRoute K f c R) {bank extra kind}
    (ok:BankOK bank a 7 4 4 11 9) (bounds:k≤7 ∧ b-k≤4 ∧ D.z≤11 ∧ D.y+D.w≤9)
    (low:extra=true → k=6 ∧ D.z≤7 ∧ D.y≤5)
    (rows:∀h:Fin (k+1),row kind bank TagBank.bound extra a k (b-k) D h):
    ∃i j,i≠j ∧ wanted kind (back (pureItem R F i)) (back (pureItem R F j)):=by
  classical
  obtain ⟨i,j,ne,pair⟩:=Finset.card_eq_two.mp C.pure
  have nil:mixed K f c=∅:=Finset.card_eq_zero.mp C.mixedSize
  have fit:=finiteActualPair K C.owns C.prefers c (bank:=bank) (mode:=0) (by rwa [C.leftSize])
    C.col C.row (emptyMode K C.mixedSize) (by rw [C.shared];exact bounds.1)
    (by rw [C.rightSize,C.shared];exact bounds.2.1) (by rw [C.allocation];exact bounds.2.2.1)
    (by rw [C.allocation];exact bounds.2.2.2) ne pair nil R F
  rw [C.shared,C.leftSize,C.rightSize,C.allocation] at fit
  refine ⟨i,j,ne,applyFilter rows fit.1 fit.2.1 fit.2.2 ?_⟩
  intro on
  obtain ⟨rfl,z,y⟩:=low on
  exact taggedPair C R F ne pair TagBank.checked ⟨bounds.2.1,z,y⟩
end Cached8101.Cross.BlockBudget.Filter16
#print axioms Cached8101.Cross.BlockBudget.Filter16.physical
