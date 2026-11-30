import PEqualNP.Research.L_meta_8101.L_meta_8101_ExactP9ThirteenAudit
import PEqualNP.Research.L_meta_8101.L_meta_8101_P9SixClosure
import PEqualNP.Research.L_meta_8101.L_meta_8101_P9CoordinateDemand
namespace Cached8101.ExactP9OccupancyAudit
def archived : Prop :=
  have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]; ∀ (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))), x2 = (20 : ℕ) → (∀ (x6 : Fin x2), Disjoint (x3 x6) (x4 x6)) → (∀ (x7 : Fin (42 : ℕ)), {x8 : Fin x2 | x7 ∈ x3 x8 ∨ x7 ∈ x4 x8}.ncard ≤ (4 : ℕ)) → (∀ (x8 x9 : Fin (42 : ℕ)), ↑x8 < (21 : ℕ) → (21 : ℕ) ≤ ↑x9 → ¬x1.Adj x8 x9 → {x13 : Fin x2 | x8 ∈ x3 x13 ∨ x8 ∈ x4 x13 ∨ x9 ∈ x3 x13 ∨ x9 ∈ x4 x13}.ncard ≤ (6 : ℕ)) → (∀ (x9 : Finset (Fin (42 : ℕ))), (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → x10 ∈ x9 ∨ x11 ∈ x9) → (∀ x11 ⊆ x9, (∀ (x13 x14 : Fin (42 : ℕ)), x1.Adj x13 x14 → x13 ∈ x11 ∨ x14 ∈ x11) → x9 ⊆ x11) → ∃ (x12 : Finset (Fin x2)) (x13 : Finset (Fin x2)), Disjoint x12 x13 ∧ x12.biUnion x3 ∪ x13.biUnion x4 = x9) → (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → ∃ (x13 : Fin x2), x10 ∈ x3 x13 ∧ x11 ∈ x4 x13 ∨ x11 ∈ x3 x13 ∧ x10 ∈ x4 x13) → False
example : archived = CachedTarget := rfl
open SixCore (core coreMem)
def OccupancyWindow (K : Candidate) (f : V→OperandId 20) (S : Finset V) :=
  ExactP9ThirteenAudit.ThirteenWindow K f S ∧
  (∀c, let A:=core K.A K.B c; let B:=core K.A K.B (!c)
    A.card=9 → B.card=10 → Cross.edges A B=13 →
      7≤(paired f).card ∧ ((pureSigns K f (!c)).card=1 → (Cross.liveLabels K f c).card+5≤(paired f).card) ∧
      ((paired f).card=9 → (Cross.liveLabels K f (!c)).card=5 ∧ (pureSigns K f c).card=2 ∧ (Cross.mixed K f c).Nonempty)) ∧
  (∀c, let k:=(paired f).card; let z:=Cross.edges (tagged f c) (tagged f (!c))
    k≤z+(pureSigns K f c).card ∨ 2*k+2≤z+2*((Cross.liveLabels K f c).card+(Cross.unpairedVertices K f c).card)) ∧
  ∀c,∃p∈sameColor c,∃q∈sameColor c,p≠q ∧ (f p).1=(f q).1 ∧
    16≤∑j∈Cross.alternatives K p q (f p) (f q),Cross.pencilCapacity (sector K c j).card
theorem fromArchive : archived ↔ ¬∃(K : Candidate) (f : V→OperandId 20) (S : Finset V), OccupancyWindow K f S := by
  constructor
  · rintro goal ⟨K,_⟩
    exact goal 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none; apply ExactP9ThirteenAudit.fromArchive.mpr
    rintro ⟨K,f,S,g⟩
    have w := g.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    refine none ⟨K,f,S,g,?_,Cross.occupiedOrSpare K w.1 w.2.1,Cross.shoreCollision K w.1⟩
    intro c; dsimp only; intro a b e
    have six : 6≤(paired f).card :=allAtLeastSix K w.1 w.2.1
    have fail : (paired f).card≠6 :=Cross.sixAtThirteenImpossible K w.1 w.2.1 a b e
    exact ⟨Nat.lt_of_le_of_ne six (Ne.symm fail),Cross.thirteenOtherUnique K w.1 w.2.1 a b e,Cross.nineThirteenLive K w.1 w.2.1 a b e⟩
end Cached8101.ExactP9OccupancyAudit
#print axioms Cached8101.ExactP9OccupancyAudit.fromArchive
