import PEqualNP.Research.L_meta_8101.L_meta_8101_ExactP7CrossingAudit
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7NineTenAll
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7PackingLaw
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7NineNoMixed
namespace Cached8101
open SixCore (core)
def PencilPacking (K : Candidate) (f : V→OperandId 20) (S : Finset V) :=
  CoreCrossings K f S ∧ ∀c, let A:=core K.A K.B c; let B:=core K.A K.B (!c)
    (A.card=9 → B.card=9 → Cross.edges A B=10 → 2≤(pureSigns K f c).card) ∧
    (A.card=9 → B.card=9 → (paired f).card=9 → Cross.mixed K f c=∅ → 11≤Cross.edges A B) ∧
    (Cross.mixCost K f c+Cross.mixCost K f (!c)≤5*(Cross.mixed K f c).card) ∧
    ((paired f).card≤(Cross.cleanTags K f c).card+Cross.mixCost K f c+Cross.unpairedEdges K f c) ∧
    (0<(pureSigns K f c).card → (pureSigns K f c).card≤3 →
      (Cross.cleanTags K f c).card≤3*(pureSigns K f c).card) ∧
    ((pureSigns K f c).card≤3 → (Cross.lowTags K f c).card≤6)

theorem pencilPackingRemainder : CachedTarget ↔ ¬∃(K : Candidate) (f : V→OperandId 20) (S : Finset V), PencilPacking K f S := by
  constructor
  · rintro goal ⟨K,_⟩; exact goal 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none; apply coreCrossingsRemainder.mpr
    rintro ⟨K,f,S,g⟩
    have w := g.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    refine none ⟨K,f,S,g,fun c => ?_⟩
    refine ⟨?_,Cross.noMixedEleven K w.1 w.2.1,Cross.globalMarkers K f c,Cross.survivingTags K w.1 c,
      fun l r => Cross.cleanPacking K w.1 w.2.1 l r,Cross.lowMateCap K w.1 w.2.1⟩
    intro a b eq
    have h := Cross.tenNeedsTwoAll K w.1 w.2.1 (c:=!c)
      (by simpa only [Bool.not_not] using a) b (by simpa only [Bool.not_not] using eq)
    simpa only [Bool.not_not] using h
end Cached8101
#print axioms Cached8101.pencilPackingRemainder

