import PEqualNP.Research.L_meta_8101.L_meta_8101_MatchedSizeWindow
namespace Cached8101
open SixCore (core)
open Restricted (activePool reciprocalPool edgeWitness)
def ReciprocalGeometry (K : Candidate) (f : V → OperandId 20) (S : Finset V) :=
  PencilGeometry K f S ∧ ∀ c,
    shoreTest (paired f).card (core K.A K.B c).card (core K.A K.B (!c)).card = true ∧
    purityFloor (paired f).card (core K.A K.B c).card ≤ (pureSigns K f c).card ∧
    (core K.A K.B c).card+3≤∑ s∈activePool K f c,(sector K c s).card ∧
    21+(reciprocalPool K f c).card ≤ (activePool K f c).card+((reciprocalPool K f c).biUnion (edgeWitness K c)).card
theorem reciprocalRemainder : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20) (S : Finset V), ReciprocalGeometry K f S := by
  constructor
  · rintro target ⟨K,_⟩
    exact target 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none
    apply matchedPencilRemainder.mpr
    rintro ⟨K,f,S,g⟩
    have ho := g.1.1.1.1.1
    have pref := g.1.1.1.1.2.1
    have geo := g.1.1.1.1.2.2.1
    exact none ⟨K,f,S,g,fun c => ⟨matchedSizeFilter K ho pref geo.tight c,purityFloorBound K ho pref geo.tight c,
      Restricted.shoreAreaDemand K ho pref c,Restricted.reciprocalCoverDemand K ho pref c⟩⟩
def shoreCounts := (List.range 16).map fun j => countPairs fun a b => shoreTest (6+j) a b && shoreTest (6+j) b a
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem matchedOrderedCounts : shoreCounts = [151,147,149,143,130,117,100,81,64,49,36,25,16,9,4,1] := by decide
end Cached8101
#print axioms Cached8101.reciprocalRemainder
#print axioms Cached8101.matchedOrderedCounts
