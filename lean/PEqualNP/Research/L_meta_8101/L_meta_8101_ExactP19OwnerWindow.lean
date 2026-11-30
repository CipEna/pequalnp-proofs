import PEqualNP.Research.L_meta_8101.L_meta_8101_ExactP18FringeAssignments
import PEqualNP.Research.L_meta_8101.L_meta_8101_P19Asymmetric
import PEqualNP.Research.L_meta_8101.L_meta_8101_P19Second
import PEqualNP.Research.L_meta_8101.L_meta_8101_P19ExampleSeparated
namespace Cached8101.ExactP19OwnerWindow
def archived : Prop :=
  have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]; ∀ (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))), x2 = (20 : ℕ) → (∀ (x6 : Fin x2), Disjoint (x3 x6) (x4 x6)) → (∀ (x7 : Fin (42 : ℕ)), {x8 : Fin x2 | x7 ∈ x3 x8 ∨ x7 ∈ x4 x8}.ncard ≤ (4 : ℕ)) → (∀ (x8 x9 : Fin (42 : ℕ)), ↑x8 < (21 : ℕ) → (21 : ℕ) ≤ ↑x9 → ¬x1.Adj x8 x9 → {x13 : Fin x2 | x8 ∈ x3 x13 ∨ x8 ∈ x4 x13 ∨ x9 ∈ x3 x13 ∨ x9 ∈ x4 x13}.ncard ≤ (6 : ℕ)) → (∀ (x9 : Finset (Fin (42 : ℕ))), (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → x10 ∈ x9 ∨ x11 ∈ x9) → (∀ x11 ⊆ x9, (∀ (x13 x14 : Fin (42 : ℕ)), x1.Adj x13 x14 → x13 ∈ x11 ∨ x14 ∈ x11) → x9 ⊆ x11) → ∃ (x12 : Finset (Fin x2)) (x13 : Finset (Fin x2)), Disjoint x12 x13 ∧ x12.biUnion x3 ∪ x13.biUnion x4 = x9) → (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → ∃ (x13 : Fin x2), x10 ∈ x3 x13 ∧ x11 ∈ x4 x13 ∨ x11 ∈ x3 x13 ∧ x10 ∈ x4 x13) → False
example : archived = CachedTarget := rfl
open Cross Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns paired actual
set_option maxHeartbeats 1500000



def shapes:List Caps:=[⟨8,3,3,2⟩,⟨7,3,3,3⟩,⟨7,3,4,2⟩,⟨7,4,3,2⟩,⟨6,4,4,2⟩]
def Residual (K:Candidate) (f:V→OperandId 20) (S:Finset V):Prop:=
  ExactP18FringeAssignments.Residual K f S ∧ ∀c,(paired f).card=6 →
    (core K.A K.B c).card=9 → (core K.A K.B (!c)).card=9 →
    (pureSigns K f c).card=2 → (pureSigns K f (!c)).card=2 →
    edges (core K.A K.B c) (core K.A K.B (!c))=16 → actual K f c∈shapes

theorem fromArchive:archived ↔ ¬∃(K:Candidate) (f:V→OperandId 20) (S:Finset V),Residual K f S:=by
  constructor
  · rintro goal ⟨K,_⟩;exact goal 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none;apply ExactP18FringeAssignments.fromArchive.mpr
    rintro ⟨K,f,S,g⟩
    obtain ⟨o,p,_t⟩:=g.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    apply none ⟨K,f,S,g,?_⟩;intro c k a b l r e
    have one:=Owner19.asymmetricBoth o p k a b l r
    have two:=Owner19.secondBoth o p k a b l r
    have tab:∀d∈Fringe18.equalityShapes,(d≠Rows19.D6352.D ∧ d≠Rows19.D6532.D) →
      (d≠Rows19.D6343.D ∧ d≠Rows19.D6433.D) → d∈shapes:=by decide +kernel
    exact tab _ (g.2.2 c k a b l r e) one two
end Cached8101.ExactP19OwnerWindow
#print axioms Cached8101.ExactP19OwnerWindow.fromArchive
