import PEqualNP.Research.L_meta_8101.L_meta_8101_P6SevenExcluded
import PEqualNP.Research.L_meta_8101.L_meta_8101_P6NineSingleCandidate
import PEqualNP.Research.L_meta_8101.L_meta_8101_P6NineDoubleCandidate
import PEqualNP.Research.L_meta_8101.L_meta_8101_NE811Conflict
import PEqualNP.Research.L_meta_8101.L_meta_8101_NE825Conflict
namespace Cached8101
open SixCore (core taggedInCore)
open Restricted
theorem nineEightPurities (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {c} (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=8) :
    (pureSigns K f (!c)).card=1 ∨ (pureSigns K f (!c)).card=2 := by
  have pool := poolSizeBound K ho pref c
  have trade := productivePoolBudget K ho pref c
  obtain ⟨p,pd⟩ := Finset.card_pos.mp (show 0<(core K.A K.B (!c)).card by omega)
  obtain ⟨s,sm,_,_⟩ := corePureSign K ho pd
  have pos := Finset.card_pos.mpr (show (pureSigns K f (!c)).Nonempty from ⟨s,sm⟩)
  omega
theorem noEightSharedNine (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {S} (tight : Matching.TightSet K (paired f).card S) {c}
    (k : (paired f).card=8) (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=8) : False := by
  rcases nineEightPurities K ho pref a b with one|two
  · obtain ⟨fr⟩ := NineAxes.frameOfPure K ho one
    obtain ⟨D⟩ := NineOneProjection.diagram K ho pref tight k a b fr
    exact NE811Trace.impossible D
  · obtain ⟨D⟩ := NineDouble.diagram K ho pref k a b two
    exact NE825Trace.impossible D

theorem eightCoreCases (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {S} (tight : Matching.TightSet K (paired f).card S) {c}
    (b : (core K.A K.B (!c)).card=8) :
    ((paired f).card=6 ∧ ((core K.A K.B c).card=9 ∨ (core K.A K.B c).card=10)) ∨
    ((paired f).card=7 ∧ (core K.A K.B c).card=9) := by
  have lb := allAtLeastSix K ho pref
  have ub := Finset.card_le_card (taggedInCore ho pref (!c))
  rw [taggedCount ho,b] at ub
  have choices := eightCoreWindow K c b
  have ex8 : (paired f).card≠8 := by
    intro k
    rcases choices with nine|ten
    · exact noEightSharedNine K ho pref tight k nine b
    · exact noEightSharedTen K ho pref tight k ten b
  by_cases six : (paired f).card=6
  · exact .inl ⟨six,choices⟩
  · have seven : (paired f).card=7 := by omega
    exact .inr ⟨seven,choices.resolve_right (fun ten => noSevenSharedTen K ho pref tight seven ten b)⟩
def unpairedWindow (k a b : Nat) :=
  eightWindow k a b && decide (b=8 → (k=6 ∧ (a=9 ∨ a=10)) ∨ (k=7 ∧ a=9))
def UnpairedGeometry (K : Candidate) (f : V→OperandId 20) (S : Finset V) :=
  MatchedCoreWindow K f S ∧ ∀c,unpairedWindow (paired f).card (core K.A K.B c).card (core K.A K.B (!c)).card=true
theorem unpairedRemainder : CachedTarget ↔ ¬∃(K : Candidate) (f : V→OperandId 20) (S : Finset V),UnpairedGeometry K f S := by
  constructor
  · rintro goal ⟨K,_⟩
    exact goal 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none
    apply matchedCoreWindowRemainder.mpr
    rintro ⟨K,f,S,g⟩
    have w := g.1.1.1.1.1.1.1
    refine none ⟨K,f,S,g,fun c => ?_⟩
    simp only [unpairedWindow,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨(g.1.2 c).1,eightCoreCases K w.1 w.2.1 w.2.2.1.tight⟩
def unpairedCounts := (List.range 16).map fun j => countPairs fun a b => unpairedWindow (6+j) a b && unpairedWindow (6+j) b a
set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem unpairedOrderedCounts : unpairedCounts=[149,143,143,143,130,117,100,81,64,49,36,25,16,9,4,1] := by decide
end Cached8101
#print axioms Cached8101.noEightSharedNine
#print axioms Cached8101.eightCoreCases
#print axioms Cached8101.unpairedRemainder
#print axioms Cached8101.unpairedOrderedCounts
