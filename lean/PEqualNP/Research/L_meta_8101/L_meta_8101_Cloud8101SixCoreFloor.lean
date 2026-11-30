import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101SixOrMore
import PEqualNP.Research.L_meta_8101.L_meta_8101_MatchingRouteCapacity
import PEqualNP.Research.L_meta_8101.L_meta_8101_AX1Conflict
import PEqualNP.Research.L_meta_8101.L_meta_8101_AX2Conflict
namespace Cached8101
open SixCore (core)

theorem sixNeedsSeven (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (six : (paired f).card = 6) (c : Bool) : 7 ≤ (core K.A K.B c).card := by
  have cap := capacityBounds K ho pref (show 5 ≤ (paired f).card by omega)
  have floor := (cap c).1
  by_contra! small
  have sc : (core K.A K.B c).card = 6 := by omega
  have other := cap (!c)
  simp only [Bool.not_not] at other
  obtain ⟨ol,_,oh,_⟩ := other
  have edge := sixBoundary K ho pref six c sc
  have options : (core K.A K.B (!c)).card = 7 ∨ (core K.A K.B (!c)).card = 8 := by
    obtain ⟨n6,n9⟩ := edge; omega
  rcases options with a|a
  · exact AX1Trace.impossible K ho pref six a (by simpa only [Bool.not_not] using sc)
  · exact AX2Trace.impossible K ho pref six a (by simpa only [Bool.not_not] using sc)

set_option maxRecDepth 4096 in
theorem sixFloorOrderedCount : countPairs (fun a b => sizeTest 6 a b && sizeTest 6 b a &&
    decide (7 ≤ a ∧ 7 ≤ b)) = 175 := by decide

def TightCapacity (K : Candidate) (f : V → OperandId 20) (S : Finset V) := ∀ c,
  (core K.A K.B c).card + 3*(pureSigns K f (!c)).card + 6 + 2*(Matching.tightExtras K f S c).card ≤
      3*(core K.A K.B (!c)).card ∧
  ((core K.A K.B c) \ (S \ Matching.leaves K S)).card ≤ 3*((freeFor K f c).card + (extraOwners K f (!c) \ S).card)
theorem sixCoreFloorRemainder : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20) (S : Finset V),
    (∀ v, Owns K.A K.B v (f v)) ∧ PrefersSingles K.A K.B f ∧ OptimalOwnerGeometry K f S ∧ CapacityBounds K (paired f).card ∧
    6 ≤ (paired f).card ∧ ((paired f).card = 6 → ∀ c, 7 ≤ (core K.A K.B c).card) ∧ TightCapacity K f S ∧
    (∀ c, (Matching.sideSet S c).card + (paired f).card ≤ (Matching.sideSet (Matching.leaves K S) c).card + (Matching.sideSet S (!c)).card) := by
  constructor
  · rintro target ⟨K,_⟩
    exact target 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none
    apply sixOrMoreRemainder.mpr
    rintro ⟨K,f,S,ho,pref,geo,cap,six,_,leaves⟩
    exact none ⟨K,f,S,ho,pref,geo,cap,six,sixNeedsSeven K ho pref,fun c => ⟨Matching.tightRouteCapacity K ho pref geo.tight c,
      Matching.externalRouteCapacity K ho pref geo.tight c⟩,leaves⟩
end Cached8101
#print axioms Cached8101.AX1Trace.impossible
#print axioms Cached8101.AX2Trace.impossible
#print axioms Cached8101.sixNeedsSeven
#print axioms Cached8101.sixCoreFloorRemainder

