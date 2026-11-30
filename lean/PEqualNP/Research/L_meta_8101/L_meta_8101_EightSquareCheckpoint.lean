import PEqualNP.Research.L_meta_8101.L_meta_8101_EightIndexing
import PEqualNP.Research.L_meta_8101.L_meta_8101_EightConflict

namespace Cached8101
open SixCore (core)

theorem eightByEightExcluded (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) (sizes : ∀ c,(core K.A K.B c).card = 8) : False := by
  obtain ⟨ix⟩ := EightSquare.indexed K ho pref four sizes
  exact EightSquare.conflict _ (EightSquare.coreRules K ho pref four ix sizes)

/-- One of the two colors must have at least nine vertices without singleton operands. -/
theorem refinedEightSquare (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) :
    (∀ c, 8 ≤ (core K.A K.B c).card ∧ (core K.A K.B c).card ≤ 11) ∧
    ∃ c, 9 ≤ (core K.A K.B c).card := by
  have bound := refinedSevenBoundary K ho pref four
  refine ⟨bound,?_⟩
  by_contra! low
  exact eightByEightExcluded K ho pref four (fun c => by have := (bound c).1; have := low c; omega)
end Cached8101
#print axioms Cached8101.eightByEightExcluded
#print axioms Cached8101.refinedEightSquare
