import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101MatchedCoreWindow
import PEqualNP.Research.L_meta_8101.L_meta_8101_P6TenCandidate
import PEqualNP.Research.L_meta_8101.L_meta_8101_TC800Conflict
import PEqualNP.Research.L_meta_8101.L_meta_8101_TC801Conflict
namespace Cached8101
open SixCore (core)
theorem noEightSharedTen (K : Candidate) {f : V → OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (k : (paired f).card=8) {c}
    (a : (core K.A K.B c).card=10) (b : (core K.A K.B (!c)).card=8) : False := by
  obtain ⟨T⟩ := Restricted.tenEightPool K ho pref tight a b
  rcases TenProjection.ports K ho pref tight k a T with h|h
  · obtain ⟨R⟩ := h
    obtain ⟨I⟩ := TenProjection.coordinates R ho k
    obtain ⟨D⟩ := TenProjection.diagramOf I ho pref tight k (by decide) (by decide)
    exact TC800Trace.impossible D
  · obtain ⟨R⟩ := h
    obtain ⟨I⟩ := TenProjection.coordinates R ho k
    obtain ⟨D⟩ := TenProjection.diagramOf I ho pref tight k (by decide) (by decide)
    exact TC801Trace.impossible D
def EightSharedTenWindow (K : Candidate) (f : V→OperandId 20) (S : Finset V) :=
  MatchedCoreWindow K f S ∧ ∀c, (paired f).card=8 → (core K.A K.B (!c)).card=8 → (core K.A K.B c).card=9
theorem eightSharedTenRemainder : CachedTarget ↔ ¬∃ (K : Candidate) (f : V→OperandId 20) (S : Finset V), EightSharedTenWindow K f S := by
  constructor
  · rintro goal ⟨K,_⟩
    exact goal 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none
    apply matchedCoreWindowRemainder.mpr
    rintro ⟨K,f,S,g⟩
    have w := g.1.1.1.1.1.1.1
    refine none ⟨K,f,S,g,fun c k b => (eightCoreWindow K c b).resolve_right ?_⟩
    exact fun a => noEightSharedTen K w.1 w.2.1 w.2.2.1.tight k a b
end Cached8101
#print axioms Cached8101.noEightSharedTen
#print axioms Cached8101.eightSharedTenRemainder
