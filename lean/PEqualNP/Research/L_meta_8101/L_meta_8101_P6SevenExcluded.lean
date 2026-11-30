import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101EightSharedTen
import PEqualNP.Research.L_meta_8101.L_meta_8101_P6SevenCandidate
import PEqualNP.Research.L_meta_8101.L_meta_8101_TD700Conflict
import PEqualNP.Research.L_meta_8101.L_meta_8101_TD701Conflict
namespace Cached8101
open SixCore (core)
theorem noSevenSharedTen (K : Candidate) {f : V → OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (k : (paired f).card=7) {c}
    (a : (core K.A K.B c).card=10) (b : (core K.A K.B (!c)).card=8) : False := by
  obtain ⟨T⟩ := Restricted.tenEightPool K ho pref tight a b
  rcases SevenTenProjection.ports K ho pref tight k a T with h|h
  · obtain ⟨R⟩ := h
    obtain ⟨I⟩ := SevenTenProjection.coordinates R ho pref k b
    obtain ⟨D⟩ := SevenTenProjection.diagramOf I ho pref tight k b (by decide) (by decide)
    exact TD700Trace.impossible D
  · obtain ⟨R⟩ := h
    obtain ⟨I⟩ := SevenTenProjection.coordinates R ho pref k b
    obtain ⟨D⟩ := SevenTenProjection.diagramOf I ho pref tight k b (by decide) (by decide)
    exact TD701Trace.impossible D
end Cached8101
#print axioms Cached8101.noSevenSharedTen
