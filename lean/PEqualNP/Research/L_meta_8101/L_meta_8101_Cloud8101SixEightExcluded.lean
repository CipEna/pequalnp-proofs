import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101CoreFloorEight
import PEqualNP.Research.L_meta_8101.L_meta_8101_MT622Conflict
namespace Cached8101
open SixCore (core)
attribute [local irreducible] core paired

def FloorGeometry (K : Candidate) (f : V → OperandId 20) (S : Finset V) :=
  MatchedGeometry K f S ∧ (∀ c, 8 ≤ (core K.A K.B c).card) ∧
  (∀ c, 4 ≤ (Restricted.activePool K f c).card ∧ (pureSigns K f c).card + 6 ≤ (core K.A K.B c).card)

def SixSquareRestriction (K : Candidate) (f : V → OperandId 20) :=
  (paired f).card = 6 → ∀ c, (core K.A K.B c).card=8 → (core K.A K.B (!c)).card ≠ 8

theorem sixEightSquareRemainder : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20) (S : Finset V),
    FloorGeometry K f S ∧ SixSquareRestriction K f := by
  constructor
  · rintro target ⟨K,_⟩
    exact target 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none
    apply coreFloorEightRemainder.mpr
    rintro ⟨K,f,S,g⟩
    exact none ⟨K,f,S,g,fun six _ a b => MT622Trace.impossible K g.1.1.1 g.1.1.2.1 six a b⟩
end Cached8101
#print axioms Cached8101.MT622Trace.impossible
#print axioms Cached8101.sixEightSquareRemainder
