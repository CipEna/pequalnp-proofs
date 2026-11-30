import PEqualNP.Research.L_meta_8101.L_meta_8101_P22SixClosed
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22HighClosed
namespace Cached8101.Cross.BlockBudget.Front21
open SixCore (core)
def sixWindow (K:Candidate) (f:V→OperandId 20):Prop:=∀c,(core K.A K.B c).card=9 → (core K.A K.B (!c)).card=11 →
    edges (core K.A K.B c) (core K.A K.B (!c))=16 → (paired f).card=7 ∨ (paired f).card=8
theorem actualSixWindow {K f S} (o:∀v,Owns K.A K.B v (f v)) (p:PrefersSingles K.A K.B f)
    (t:Matching.TightSet K (paired f).card S):sixWindow K f:=by
  intro c a b e
  exact (show ∀n:Nat,6≤n → n≤8 → n≠6 → n=7 ∨ n=8 from by intro n lo hi ne;omega)
    (paired f).card (allAtLeastSix K o p) (nineElevenAtMostEight o p t a b e)
    (fun k=>sixSignsExcluded o p t k a b e)
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.actualSixWindow
