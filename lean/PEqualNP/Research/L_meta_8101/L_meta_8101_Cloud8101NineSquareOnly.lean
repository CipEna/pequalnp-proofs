import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101CertifiedInputs
import PEqualNP.Research.L_meta_8101.L_meta_8101_NO9Conflict
namespace Cached8101
open SixCore (core)

theorem nineSquareOnly (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) : ∀ c, (core K.A K.B c).card = 9 :=
  nineSquareIfChecked NO9Trace.d186685 K ho pref five

theorem nineSquareOnlyRemainder : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20) (S : Finset V),
    (∀ v, Owns K.A K.B v (f v)) ∧ PrefersSingles K.A K.B f ∧ OptimalOwnerGeometry K f S ∧ CapacityBounds K (paired f).card ∧
    ((6 ≤ (paired f).card ∧ ((paired f).card = 6 → SixBoundary K)) ∨
      ((paired f).card = 5 ∧ ∀ c, (core K.A K.B c).card = 9)) := by
  constructor
  · rintro target ⟨K,_⟩
    exact target 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro h
    apply certifiedInputsRemainder.mpr
    rintro ⟨K,f,S,ho,pref,geo,cap,rest⟩
    apply h
    exact ⟨K,f,S,ho,pref,geo,cap,rest.imp_right (fun g => ⟨g.1,nineSquareOnly K ho pref g.1⟩)⟩
end Cached8101
#print axioms Cached8101.NO9Trace.d186685
#print axioms Cached8101.nineSquareOnly
#print axioms Cached8101.nineSquareOnlyRemainder

