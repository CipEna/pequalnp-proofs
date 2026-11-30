import PEqualNP.Research.L_meta_8101.L_meta_8101_OS8Conflict
namespace Cached8101
open SixCore (core)

/-- Erasing the unique mixed exception on a suitable side gives eight
ordinary rows. The checked finite contradiction excludes the square. -/
theorem nineSquareFalse (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (sizes : ∀ c, (core K.A K.B c).card = 9) : False := by
  obtain ⟨c,⟨window⟩⟩ := Restricted.squareWindow K ho pref five sizes
  exact OS8Trace.noWindow window
end Cached8101
#print axioms Cached8101.nineSquareFalse

