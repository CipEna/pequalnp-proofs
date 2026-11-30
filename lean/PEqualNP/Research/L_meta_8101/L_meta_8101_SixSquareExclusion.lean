import PEqualNP.Research.L_meta_8101.L_meta_8101_MatchedSixPlane
import PEqualNP.Research.L_meta_8101.L_meta_8101_M6Conflict
namespace Cached8101
open SixCore (core)
theorem sixSquareFalse (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (six : (paired f).card = 6)
    (sizes : ∀ c, (core K.A K.B c).card = 6) : False := by
  obtain ⟨ix⟩ := M6.makeIndex K ho pref six sizes
  obtain ⟨m,rules⟩ := M6.fromPlane K ho pref ix
  exact M6Trace.noModel m rules
end Cached8101
#print axioms Cached8101.sixSquareFalse

