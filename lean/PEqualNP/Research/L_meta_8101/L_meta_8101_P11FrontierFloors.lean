import PEqualNP.Research.L_meta_8101.L_meta_8101_P11NoWindow9
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11NoWindow10
namespace Cached8101.Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 850000
theorem frontierFloors (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {S} (tight : Matching.TightSet K (paired f).card S) (c : Bool)
    (a : (core K.A K.B c).card=9) :
    ((core K.A K.B (!c)).card=9 → 14≤edges (core K.A K.B c) (core K.A K.B (!c))) ∧
    ((core K.A K.B (!c)).card=10 → 15≤edges (core K.A K.B c) (core K.A K.B (!c))) := by
  constructor
  · intro b
    have prev:=squareAtLeastThirteen K ho pref tight c a b
    by_contra! small
    have eq : edges (core K.A K.B c) (core K.A K.B (!c))=13:=by omega
    by_cases s : (pureSigns K f c).card≤(pureSigns K f (!c)).card
    · exact noWindow9 K ho pref tight c a b s eq
    · apply noWindow9 K ho pref tight (!c) b
      · simpa only [Bool.not_not] using a
      · simp only [Bool.not_not]; omega
      · rw [Bool.not_not,symmetric]; exact eq
  · intro b
    have prev:=(newFloors K ho pref tight c).1 a b
    by_contra! small
    exact noWindow10 K ho pref tight c a b (by omega)
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.frontierFloors
