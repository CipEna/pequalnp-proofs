import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101OppositeCoreNine
import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneTenExclusion
import PEqualNP.Research.L_meta_8101.L_meta_8101_PlaneTenCandidate
import PEqualNP.Research.L_meta_8101.L_meta_8101_SixTwelveEightExcluded
import PEqualNP.Research.L_meta_8101.L_meta_8101_UniqueSectorEleven
namespace Cached8101
open SixCore (core coreMem)
theorem matchedUniqueNine (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (seven : 7≤(paired f).card)
    {c j} (unique : pureSigns K f c = {j}) : (core K.A K.B c).card ≤ 9 := by
  have maxTen := Restricted.matchedUniquePureTen K ho pref tight (by omega) unique
  by_contra! big
  have size : (core K.A K.B c).card=10 := by omega
  have sd : core K.A K.B c ⊆ sameColor c := fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  exact Plane21.excludesTen ((Plane21.shoreCard sd).trans size) (Plane21.uniqueConditions K ho pref tight seven unique)

def PencilGeometry (K : Candidate) (f : V → OperandId 20) (S : Finset V) :=
  WitnessGeometry K f S ∧ (∀ c j, pureSigns K f c={j} → (sector K c j).card≤11) ∧
  (7≤(paired f).card → ∀ c j, pureSigns K f c={j} → (core K.A K.B c).card≤9) ∧
  ((paired f).card=6 → ∀ c, (core K.A K.B c).card=12 → (core K.A K.B (!c)).card ≠ 8)
theorem matchedPencilRemainder : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20) (S : Finset V), PencilGeometry K f S := by
  constructor
  · rintro target ⟨K,_⟩
    exact target 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none
    apply witnessRemainder.mpr
    rintro ⟨K,f,S,g⟩
    have ho := g.1.1.1.1
    have pref := g.1.1.1.2.1
    have geo := g.1.1.1.2.2.1
    have lo := allAtLeastSix K ho pref
    refine none ⟨K,f,S,g,fun c _ one => uniqueSectorEleven K ho pref one ((show 4≤(paired f).card by omega).trans_eq (taggedCount ho c).symm),
      fun seven _ _ one => matchedUniqueNine K ho pref geo.tight seven one,fun six _ a b => Restricted.sixTwelveEight K ho pref six a b⟩
end Cached8101
#print axioms Cached8101.matchedUniqueNine
#print axioms Cached8101.matchedPencilRemainder
