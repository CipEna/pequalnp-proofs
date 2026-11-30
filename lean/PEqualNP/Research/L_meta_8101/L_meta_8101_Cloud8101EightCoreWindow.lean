import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101ReciprocalGeometry
import PEqualNP.Research.L_meta_8101.L_meta_8101_ElevenEightExcluded
namespace Cached8101
open SixCore (core)
def eightWindow (k a b : Nat) := shoreTest k a b && decide (b=8 → a=9 ∨ a=10)
theorem eightCoreWindow (K : Candidate) (c : Bool) (b : (core K.A K.B (!c)).card=8) :
    (core K.A K.B c).card=9 ∨ (core K.A K.B c).card=10 := by
  obtain ⟨f,S,ho,pref,tight,_⟩ := Matching.attainedDeficiency K
  have low := eightNeedsNine K (!c) b
  simp only [Bool.not_not] at low
  have high := (witnessSizeBounds K ho pref c).1 b
  have n12 : (core K.A K.B c).card≠12 := fun a => Restricted.noTwelveEight K ho pref (allAtLeastSix K ho pref) a b
  have n11 : (core K.A K.B c).card≠11 := fun a => Restricted.noElevenEight K ho pref tight a b
  omega

def EightCoreGeometry (K : Candidate) (f : V → OperandId 20) (S : Finset V) :=
  ReciprocalGeometry K f S ∧ ∀c,eightWindow (paired f).card (core K.A K.B c).card (core K.A K.B (!c)).card=true ∧
    ∀ j, pureSigns K f c={j} → ∀ l∈tagged f (!c), (near l ∩ core K.A K.B c).card≤3
theorem eightCoreRemainder : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20) (S : Finset V), EightCoreGeometry K f S := by
  constructor
  · rintro target ⟨K,_⟩
    exact target 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none
    apply reciprocalRemainder.mpr
    rintro ⟨K,f,S,g⟩
    have w := g.1.1.1.1.1
    have ho := w.1
    have pref := w.2.1
    have geo := w.2.2.1
    refine none ⟨K,f,S,g,fun c => ⟨?_,fun _ pure _ tag =>
      Plane21.matchedPencilThreeSix K ho pref geo.tight (allAtLeastSix K ho pref) pure tag⟩⟩
    simp only [eightWindow,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨(g.2 c).1,eightCoreWindow K c⟩

def finalCounts := (List.range 16).map fun j => countPairs fun a b => eightWindow (6+j) a b && eightWindow (6+j) b a
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem finalOrderedCounts : finalCounts=[149,145,147,143,130,117,100,81,64,49,36,25,16,9,4,1] := by decide
end Cached8101
#print axioms Cached8101.eightCoreWindow
#print axioms Cached8101.eightCoreRemainder
#print axioms Cached8101.finalOrderedCounts
