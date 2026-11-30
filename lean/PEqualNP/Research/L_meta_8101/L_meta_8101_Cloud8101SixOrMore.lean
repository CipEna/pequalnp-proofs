import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101NineSquareOnly
import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveSharedNineSquare
import PEqualNP.Research.L_meta_8101.L_meta_8101_MatchingShoreLeaves
namespace Cached8101
open SixCore (core)

theorem fiveSharedImpossible (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) :
    (paired f).card ≠ 5 := fun five => nineSquareFalse K ho pref five (nineSquareOnly K ho pref five)

theorem allAtLeastSix (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) :
    6 ≤ (paired f).card := by
  have lower := Matching.allAtLeastFive K ho pref
  have ex := fiveSharedImpossible K ho pref
  omega

theorem sixOrMoreRemainder : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20) (S : Finset V),
    (∀ v, Owns K.A K.B v (f v)) ∧ PrefersSingles K.A K.B f ∧ OptimalOwnerGeometry K f S ∧ CapacityBounds K (paired f).card ∧
    6 ≤ (paired f).card ∧ ((paired f).card = 6 → SixBoundary K) ∧
    (∀ c, (Matching.sideSet S c).card + (paired f).card ≤ (Matching.sideSet (Matching.leaves K S) c).card + (Matching.sideSet S (!c)).card) := by
  constructor
  · rintro target ⟨K,_⟩
    exact target 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none
    apply nineSquareOnlyRemainder.mpr
    rintro ⟨K,f,S,ho,pref,geo,cap,rest⟩
    rcases rest with ⟨six,bound⟩|⟨five,_⟩
    · exact none ⟨K,f,S,ho,pref,geo,cap,six,bound,Matching.shoreLeafBudget K ho pref geo.tight⟩
    · exact fiveSharedImpossible K ho pref five
end Cached8101
#print axioms Cached8101.fiveSharedImpossible
#print axioms Cached8101.allAtLeastSix
#print axioms Cached8101.sixOrMoreRemainder

