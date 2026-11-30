import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Context
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16BankA10
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16SevenTwelve
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeLimit
namespace Cached8101.Cross.BlockBudget.State
open SixCore (core)
attribute [local irreducible] near core vertices pureSigns
variable {K f S c k a b p q m D} (C : State K f S c k a b p q m D)
include C
theorem byProfile {bank mode J Z O kmax} (allowed : Allowed K f c mode) (ok : BankOK bank a kmax 4 J Z O)
    (small : k≤kmax ∧ b-k≤J ∧ D.z≤Z ∧ D.y+D.w≤O ∧ p≤2 ∧ m≤1)
    (no : ¬SmallProfile bank a k (b-k) p mode D) : False:=by
  have live:=finiteShore K C.owns C.prefers c (bank:=bank) (by rwa [C.leftSize]) C.col C.row allowed
    (by rw [C.shared]; exact small.1) (by rw [C.rightSize,C.shared]; exact small.2.1) (by rw [C.allocation]; exact small.2.2.1)
    (by rw [C.allocation]; exact small.2.2.2.1) (by rw [C.pure]; exact small.2.2.2.2.1)
    (by rw [C.mixedSize]; exact small.2.2.2.2.2)
  rw [C.leftSize,C.shared,C.rightSize,C.pure,C.allocation] at live
  exact no live
end Cached8101.Cross.BlockBudget.State
namespace Cached8101.Cross.BlockBudget
theorem sevenTwelveImpossible {K f S c} (C:State K f S c 7 9 10 2 2 1 ⟨12,1,1,1⟩) (ty:countTypes K f c=⟨0,0,1⟩):False:=by
  have allowed:=(modeBounds K C.owns C.prefers C.tight c).2;rw [ty] at allowed
  exact C.flip.byProfile allowed TwelveA10.checked (by decide) P16SevenTwelve.checked
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.sevenTwelveImpossible
