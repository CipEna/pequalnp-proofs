import PEqualNP.Research.L_meta_8101.L_meta_8101_ExactP21Collective
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21CollectiveHolders
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21SizeTails
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Inv9X10K8
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Inv9X10K9
namespace Cached8101.ExactP21HighWindow
def archived : Prop :=
  have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]; ∀ (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))), x2 = (20 : ℕ) → (∀ (x6 : Fin x2), Disjoint (x3 x6) (x4 x6)) → (∀ (x7 : Fin (42 : ℕ)), {x8 : Fin x2 | x7 ∈ x3 x8 ∨ x7 ∈ x4 x8}.ncard ≤ (4 : ℕ)) → (∀ (x8 x9 : Fin (42 : ℕ)), ↑x8 < (21 : ℕ) → (21 : ℕ) ≤ ↑x9 → ¬x1.Adj x8 x9 → {x13 : Fin x2 | x8 ∈ x3 x13 ∨ x8 ∈ x4 x13 ∨ x9 ∈ x3 x13 ∨ x9 ∈ x4 x13}.ncard ≤ (6 : ℕ)) → (∀ (x9 : Finset (Fin (42 : ℕ))), (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → x10 ∈ x9 ∨ x11 ∈ x9) → (∀ x11 ⊆ x9, (∀ (x13 x14 : Fin (42 : ℕ)), x1.Adj x13 x14 → x13 ∈ x11 ∨ x14 ∈ x11) → x9 ⊆ x11) → ∃ (x12 : Finset (Fin x2)) (x13 : Finset (Fin x2)), Disjoint x12 x13 ∧ x12.biUnion x3 ∪ x13.biUnion x4 = x9) → (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → ∃ (x13 : Fin x2), x10 ∈ x3 x13 ∧ x11 ∈ x4 x13 ∨ x11 ∈ x3 x13 ∧ x10 ∈ x4 x13) → False
example : archived = CachedTarget := rfl
open Cross Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns paired actual
set_option maxHeartbeats 1500000





open Cross.BlockBudget.Front21
def win9x10 (k:Nat):List (Nat×Nat×TypeCount×Caps):=
  match k with
  | 8=>P21Inv9X10K8.leftOver
  | 9=>P21Inv9X10K9.leftOver
  | _=>[]
def condition9x10 (K:Candidate) (f:V→OperandId 20):Prop:=∀c,(core K.A K.B c).card=9 → (core K.A K.B (!c)).card=10 → edges (core K.A K.B c) (core K.A K.B (!c))=16 → 8≤(paired f).card → ((pureSigns K f c).card,(pureSigns K f (!c)).card,countTypes K f c,actual K f c)∈win9x10 (paired f).card
theorem prove9x10 {K f S} (o:∀v,Owns K.A K.B v (f v)) (p:PrefersSingles K.A K.B f) (t:Matching.TightSet K (paired f).card S):condition9x10 K f:=by
  intro c a b e low
  have hi:=Finset.card_le_card (SixCore.taggedInCore o p c);rw [taggedCount o,a] at hi
  have bot:=allAtLeastSix K o p
  rcases (show (paired f).card=8 ∨ (paired f).card=9 by omega) with h|h
  · rw [h];exact P21Inv9X10K8.checked o p t h a b rfl rfl rfl e
  · rw [h];exact P21Inv9X10K9.checked o p t h a b rfl rfl rfl e
def Residual (K:Candidate) (f:V→OperandId 20) (S:Finset V):Prop:=
  ExactP21Collective.Residual K f S ∧ condition9x10 K f
theorem fromArchive:archived ↔ ¬∃(K:Candidate) (f:V→OperandId 20) (S:Finset V),Residual K f S:=by
  constructor
  · rintro goal ⟨K,_⟩;exact goal 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro no;apply ExactP21Collective.fromArchive.mpr
    rintro ⟨K,f,S,g⟩
    obtain ⟨o,p,t⟩:=g.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    exact no ⟨K,f,S,g,prove9x10 o p t⟩
end Cached8101.ExactP21HighWindow
#print axioms Cached8101.ExactP21HighWindow.fromArchive
