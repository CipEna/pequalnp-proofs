import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101EightCoreUnpaired
import PEqualNP.Research.L_meta_8101.L_meta_8101_P6LowCandidate
import PEqualNP.Research.L_meta_8101.L_meta_8101_NL625Conflict
import PEqualNP.Research.L_meta_8101.L_meta_8101_NL725Conflict
namespace Cached8101
open SixCore (core)
open Restricted
theorem noTwoPureNineLow (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {S} (tight : Matching.TightSet K (paired f).card S) {c}
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=8)
    (two : (pureSigns K f (!c)).card=2) : False := by
  rcases eightCoreCases K ho pref tight b with ⟨six,_⟩|⟨seven,_⟩
  · obtain ⟨D⟩ := NineLow.diagram K ho pref (k:=6) six (by decide) (by decide) a b two
    exact NL625Trace.impossible D
  · obtain ⟨D⟩ := NineLow.diagram K ho pref (k:=7) seven (by decide) (by decide) a b two
    exact NL725Trace.impossible D
theorem uniquePureOnEight (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {S} (tight : Matching.TightSet K (paired f).card S) {c}
    (b : (core K.A K.B (!c)).card=8) : (pureSigns K f (!c)).card=1 := by
  rcases eightCoreWindow K c b with nine|ten
  · exact (nineEightPurities K ho pref nine b).resolve_right (noTwoPureNineLow K ho pref tight nine b)
  · exact (witnessSizeBounds K ho pref c).2.2.1 b (by omega)
def PureEightGeometry (K : Candidate) (f : V→OperandId 20) (S : Finset V) :=
  UnpairedGeometry K f S ∧ ∀c, (core K.A K.B (!c)).card=8 → (pureSigns K f (!c)).card=1
theorem pureEightRemainder : CachedTarget ↔ ¬∃(K : Candidate) (f : V→OperandId 20) (S : Finset V), PureEightGeometry K f S := by
  constructor
  · rintro goal ⟨K,_⟩
    exact goal 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none
    apply unpairedRemainder.mpr
    rintro ⟨K,f,S,g⟩
    have w := g.1.1.1.1.1.1.1.1
    exact none ⟨K,f,S,g,fun _ => uniquePureOnEight K w.1 w.2.1 w.2.2.1.tight⟩
end Cached8101
#print axioms Cached8101.uniquePureOnEight
#print axioms Cached8101.pureEightRemainder
