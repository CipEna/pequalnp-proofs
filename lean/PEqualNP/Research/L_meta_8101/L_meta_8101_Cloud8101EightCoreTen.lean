import PEqualNP.Research.L_meta_8101.L_meta_8101_P6ActiveOwners
import PEqualNP.Research.L_meta_8101.L_meta_8101_RX610Conflict
import PEqualNP.Research.L_meta_8101.L_meta_8101_RX620Conflict
import PEqualNP.Research.L_meta_8101.L_meta_8101_RX621Conflict
import PEqualNP.Research.L_meta_8101.L_meta_8101_RX611Conflict
namespace Cached8101
open SixCore (core taggedInCore)
open Restricted
theorem noReciprocalDiagram (a t : Bool) (D : RecipSix.Diagram a t) : False := by
  cases a <;> cases t
  · exact RX620Trace.impossible D
  · exact RX621Trace.impossible D
  · exact RX610Trace.impossible D
  · exact RX611Trace.impossible D
theorem fourOppositeOwners (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) {c}
    (b : (core K.A K.B (!c)).card=8) : 4 ≤ (activeOppositeOwners K f c).card := by
  by_contra! low
  obtain ⟨t,⟨D⟩⟩ := threeOwnersRepresent K ho pref tight b (by omega)
  exact noReciprocalDiagram _ _ D
theorem tenAcrossEight (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) {c}
    (b : (core K.A K.B (!c)).card=8) :
    (core K.A K.B c).card=10 ∧ (paired f).card=6 ∧ (pureSigns K f (!c)).card=1 ∧
    activeOppositeOwners K f c=core K.A K.B c \ tagged f c := by
  have k := sharedSixOnEight K ho pref tight b
  have lim := fourOppositeOwners K ho pref tight b
  have sub : activeOppositeOwners K f c ⊆ core K.A K.B c \ tagged f c := Finset.filter_subset _ _
  have cap := Finset.card_le_card sub
  rw [Finset.card_sdiff_of_subset (taggedInCore ho pref c),taggedCount ho,k] at cap
  have size := eightCoreWindow K c b
  have ten : (core K.A K.B c).card=10 := size.resolve_left (by omega)
  refine ⟨ten,k,uniquePureOnEight K ho pref tight b,Finset.eq_of_subset_of_card_le sub ?_⟩
  rw [Finset.card_sdiff_of_subset (taggedInCore ho pref c),taggedCount ho,k,ten]
  exact lim
def tenWindow (k a b : Nat) := sixWindow k a b && decide (b=8 → a=10)
def TenAcrossGeometry (K : Candidate) (f : V→OperandId 20) (S : Finset V) :=
  SixEightGeometry K f S ∧ (∀c,tenWindow (paired f).card (core K.A K.B c).card (core K.A K.B (!c)).card=true) ∧
  ∀c,(core K.A K.B (!c)).card=8 → activeOppositeOwners K f c=core K.A K.B c \ tagged f c
theorem tenAcrossRemainder : CachedTarget ↔ ¬∃(K : Candidate) (f : V→OperandId 20) (S : Finset V), TenAcrossGeometry K f S := by
  constructor
  · rintro goal ⟨K,_⟩
    exact goal 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none
    apply sixEightRemainder.mpr
    rintro ⟨K,f,S,g⟩
    have w := g.1.1.1.1.1.1.1.1.1.1
    have facts := fun c => @tenAcrossEight K f w.1 w.2.1 S w.2.2.1.tight c
    refine none ⟨K,f,S,g,fun c => ?_,fun c b => (facts c b).2.2.2⟩
    simp only [tenWindow,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨g.2 c,fun b => (facts c b).1⟩
def tenWindowCounts := (List.range 16).map fun j => countPairs fun a b => tenWindow (6+j) a b && tenWindow (6+j) b a
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem tenWindowOrderedCounts : tenWindowCounts=[147,141,143,143,130,117,100,81,64,49,36,25,16,9,4,1] := by decide
end Cached8101
#print axioms Cached8101.fourOppositeOwners
#print axioms Cached8101.tenAcrossEight
#print axioms Cached8101.tenAcrossRemainder
#print axioms Cached8101.tenWindowOrderedCounts
