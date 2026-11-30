import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101EightCorePure
import PEqualNP.Research.L_meta_8101.L_meta_8101_P6SevenNineCandidate
import PEqualNP.Research.L_meta_8101.L_meta_8101_P6SyntheticPencil
import PEqualNP.Research.L_meta_8101.L_meta_8101_P6ThreeNarrow
namespace Cached8101
open SixCore (core)
open Restricted
theorem noSevenSharedNine (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (k : (paired f).card=7) {c}
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=8) : False := by
  obtain ⟨fr⟩ := NineAxes.frameOfPure K ho (uniquePureOnEight K ho pref tight b)
  rcases SevenNine.ports K ho pref k a b fr with hr|hr
  · obtain ⟨R⟩ := hr
    obtain ⟨I⟩ := SevenNine.coordinates R ho pref k b
    obtain ⟨D⟩ := SevenNine.diagramOf I ho pref tight k b (by decide) (by decide)
    exact TD700Trace.impossible D
  · obtain ⟨R⟩ := hr
    obtain ⟨I⟩ := SevenNine.coordinates R ho pref k b
    obtain ⟨D⟩ := SevenNine.diagramOf I ho pref tight k b (by decide) (by decide)
    exact TD701Trace.impossible D
theorem sharedSixOnEight (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {S} (tight : Matching.TightSet K (paired f).card S) {c}
    (b : (core K.A K.B (!c)).card=8) : (paired f).card=6 := by
  rcases eightCoreCases K ho pref tight b with six|⟨seven,nine⟩
  · exact six.1
  · exact (noSevenSharedNine K ho pref tight seven nine b).elim
def sixWindow (k a b : Nat) := unpairedWindow k a b && decide (b=8 → k=6)
def SixEightGeometry (K : Candidate) (f : V→OperandId 20) (S : Finset V) :=
  PureEightGeometry K f S ∧ ∀c,sixWindow (paired f).card (core K.A K.B c).card (core K.A K.B (!c)).card=true
theorem sixEightRemainder : CachedTarget ↔ ¬∃(K : Candidate) (f : V→OperandId 20) (S : Finset V), SixEightGeometry K f S := by
  constructor
  · rintro goal ⟨K,_⟩
    exact goal 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none
    apply pureEightRemainder.mpr
    rintro ⟨K,f,S,g⟩
    have w := g.1.1.1.1.1.1.1.1.1
    refine none ⟨K,f,S,g,fun c => ?_⟩
    simp only [sixWindow,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨g.1.2 c,sharedSixOnEight K w.1 w.2.1 w.2.2.1.tight⟩
def sixWindowCounts := (List.range 16).map fun j => countPairs fun a b => sixWindow (6+j) a b && sixWindow (6+j) b a
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem sixWindowOrderedCounts : sixWindowCounts=[149,141,143,143,130,117,100,81,64,49,36,25,16,9,4,1] := by decide
end Cached8101
#print axioms Cached8101.noSevenSharedNine
#print axioms Cached8101.sharedSixOnEight
#print axioms Cached8101.sixEightRemainder
#print axioms Cached8101.sixWindowOrderedCounts
