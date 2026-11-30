import PEqualNP.Research.L_meta_8101.L_meta_8101_ExactP21AsymmetricHolders
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21OneSeven
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22HighClosed
namespace Cached8101.ExactP22ClearHolders
def archived : Prop :=
  have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]; ∀ (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))), x2 = (20 : ℕ) → (∀ (x6 : Fin x2), Disjoint (x3 x6) (x4 x6)) → (∀ (x7 : Fin (42 : ℕ)), {x8 : Fin x2 | x7 ∈ x3 x8 ∨ x7 ∈ x4 x8}.ncard ≤ (4 : ℕ)) → (∀ (x8 x9 : Fin (42 : ℕ)), ↑x8 < (21 : ℕ) → (21 : ℕ) ≤ ↑x9 → ¬x1.Adj x8 x9 → {x13 : Fin x2 | x8 ∈ x3 x13 ∨ x8 ∈ x4 x13 ∨ x9 ∈ x3 x13 ∨ x9 ∈ x4 x13}.ncard ≤ (6 : ℕ)) → (∀ (x9 : Finset (Fin (42 : ℕ))), (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → x10 ∈ x9 ∨ x11 ∈ x9) → (∀ x11 ⊆ x9, (∀ (x13 x14 : Fin (42 : ℕ)), x1.Adj x13 x14 → x13 ∈ x11 ∨ x14 ∈ x11) → x9 ⊆ x11) → ∃ (x12 : Finset (Fin x2)) (x13 : Finset (Fin x2)), Disjoint x12 x13 ∧ x12.biUnion x3 ∪ x13.biUnion x4 = x9) → (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → ∃ (x13 : Fin x2), x10 ∈ x3 x13 ∧ x11 ∈ x4 x13 ∨ x11 ∈ x3 x13 ∧ x10 ∈ x4 x13) → False
example : archived = CachedTarget := rfl
open Cross Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns paired actual
set_option maxHeartbeats 1500000





open Cross.BlockBudget.Front21
def eleven (K:Candidate) (f:V→OperandId 20):Prop:=∀c,(core K.A K.B c).card=9 → (core K.A K.B (!c)).card=11 →
    edges (core K.A K.B c) (core K.A K.B (!c))=16 → (paired f).card≤8
def seven (K:Candidate) (f:V→OperandId 20):Prop:=∀c,(paired f).card=7 → (core K.A K.B c).card=9 → (core K.A K.B (!c)).card=10 →
    edges (core K.A K.B c) (core K.A K.B (!c))=16 → 2≤(pureSigns K f c).card
def Residual (K:Candidate) (f:V→OperandId 20) (S:Finset V):Prop:=ExactP21AsymmetricHolders.Residual K f S ∧ eleven K f ∧ seven K f
theorem fromArchive:archived ↔ ¬∃(K:Candidate)(f:V→OperandId 20)(S:Finset V),Residual K f S:=by
  constructor
  · rintro goal ⟨K,_⟩;exact goal 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro no;apply ExactP21AsymmetricHolders.fromArchive.mpr
    rintro ⟨K,f,S,hg⟩
    let prev:=hg.1.1.1
    obtain ⟨o,p,t⟩:=prev.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    exact no ⟨K,f,S,hg,(fun _ a b e=>nineElevenAtMostEight o p t a b e),(fun _ k a b e=>sevenNeedsTwo o p t k a b e)⟩
end Cached8101.ExactP22ClearHolders
#print axioms Cached8101.ExactP22ClearHolders.fromArchive
