import PEqualNP.Research.L_meta_8101.L_meta_8101_ExactP7NineFloorAudit
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7NineStrict
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7TwelveCross
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7CleanOrder
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7Histograms
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7Sharp
namespace Cached8101
open SixCore (core coreMem)
def CoreCrossings (K : Candidate) (f : V→OperandId 20) (S : Finset V) :=
  BothNine K f S ∧ ∀c, let A:=core K.A K.B c; let B:=core K.A K.B (!c)
    Cross.PairProfile K f c ∧
    Cross.feasible A.card B.card (Cross.edges A B) ∧
    (A.card=9 → B.card=9 → 10≤Cross.edges A B) ∧
    (A.card=9 → B.card=10 → 12≤Cross.edges A B) ∧
    (A.card=10 → B.card=10 → 15≤Cross.edges A B) ∧
    (A.card=9 → B.card=10 → Cross.edges A B=12 → 2≤(pureSigns K f (!c)).card) ∧
    (A.card=10 → B.card=9 → Cross.edges A B=12 →
      (∀y∈B,Cross.degree A y=1 ∨ Cross.degree A y=2) ∧
      (∀y∈sameColor (!c) \ B,Cross.degree A y=3 ∨ Cross.degree A y=4))

theorem coreCrossingsRemainder : CachedTarget ↔ ¬∃(K : Candidate) (f : V→OperandId 20) (S : Finset V), CoreCrossings K f S := by
  constructor
  · rintro goal ⟨K,_⟩; exact goal 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none; apply bothNineRemainder.mpr
    rintro ⟨K,f,S,g⟩
    have w := g.1.1.1.1.1.1.1.1.1.1.1.1.1
    refine none ⟨K,f,S,g,fun c => ?_⟩
    have ap : core K.A K.B c⊆sameColor c := fun _ h => mem_sameColor.mpr (coreMem.mp h).1
    have bp : core K.A K.B (!c)⊆sameColor (!c) := fun _ h => mem_sameColor.mpr (coreMem.mp h).1
    have bounds := Cross.fourBounds ap bp
    refine ⟨Cross.pairProfileOf K w.1 w.2.1 c,Cross.feasibleOf ap bp,Cross.nineStrict K w.1 w.2.1,bounds.2.2.1,bounds.2.2.2,?_,Cross.tenAgainstNine ap bp⟩
    intro nine ten h
    exact Cross.twelveNeedsTwo K w.1 w.2.1 ten nine ((Cross.symmetric _ _).trans h)
end Cached8101
#print axioms Cached8101.coreCrossingsRemainder

