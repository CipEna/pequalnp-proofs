import PEqualNP.Research.L_meta_8101.L_meta_8101_ExactP7PackingAudit
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7CrossCharge
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7UnitalPure
namespace Cached8101
open SixCore (core)
def CrossingBudget (K : Candidate) (f : V→OperandId 20) (S : Finset V) :=
  PencilPacking K f S ∧ ∀c, let A:=core K.A K.B c; let B:=core K.A K.B (!c)
    (Odd A.card → Cross.evenLines A c=∅ ∨ 6≤(Cross.evenLines A c).card) ∧
    (A.card=9 → B.card=9 → 11≤Cross.edges A B) ∧
    (A.card=9 → B.card=10 → Cross.edges A B=12 →
      (∀y∈sameColor (!c),Cross.degree A y=1 ∨ Cross.degree A y=3) ∧ Cross.frequency A B 3=1 ∧ 2≤(pureSigns K f c).card) ∧
    ((∀y∈B,Cross.degree A y≤2) →
      2*(paired f).card≤B.card+(Cross.lowTags K f c).card+Cross.mixCost K f c+Cross.frequency A B 2) ∧
    ((pureSigns K f c).card≤2 → (Cross.lowTags K f c).card≤4) ∧
    (A.card=9 → B.card=9 → Cross.edges A B=10 → (paired f).card=8 → Cross.mixed K f c=∅ →
      (pureSigns K f c).card=3 ∧ (pureSigns K f (!c)).card=3)
theorem crossingBudgetRemainder : CachedTarget ↔ ¬∃(K : Candidate) (f : V→OperandId 20) (S : Finset V), CrossingBudget K f S := by
  constructor
  · rintro goal ⟨K,_⟩; exact goal 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none; apply pencilPackingRemainder.mpr
    rintro ⟨K,f,S,g⟩
    have w := g.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    refine none ⟨K,f,S,g,fun c => ?_⟩
    have ap : core K.A K.B c⊆sameColor c := fun _ h => mem_sameColor.mpr (SixCore.coreMem.mp h).1
    have bp : core K.A K.B (!c)⊆sameColor (!c) := fun _ h => mem_sameColor.mpr (SixCore.coreMem.mp h).1
    refine ⟨Cross.evenLineGap ap,Cross.nineAtLeastEleven K w.1 w.2.1,?_,Cross.chargeDoubles K w.1 w.2.1,Cross.lowMateTwoCap K w.1 w.2.1,Cross.eightTagsBalanced K w.1 w.2.1⟩
    intro a b eq
    obtain ⟨all,one⟩ := Cross.twelvePencils ap bp a b eq
    have pure := Cross.smallTwelveNeedsTwo K w.1 w.2.1 (c:=!c) (by simpa only [Bool.not_not] using a) b (by simpa only [Bool.not_not] using eq)
    exact ⟨all,one,by simpa only [Bool.not_not] using pure⟩
end Cached8101
#print axioms Cached8101.crossingBudgetRemainder

