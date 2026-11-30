import PEqualNP.Research.L_meta_8101.L_meta_8101_ExactP9MatchedIncidences
import PEqualNP.Research.L_meta_8101.L_meta_8101_P9CrownProfile
namespace Cached8101.ExactP9IncidenceCrown
def archived : Prop :=
  have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]; ∀ (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))), x2 = (20 : ℕ) → (∀ (x6 : Fin x2), Disjoint (x3 x6) (x4 x6)) → (∀ (x7 : Fin (42 : ℕ)), {x8 : Fin x2 | x7 ∈ x3 x8 ∨ x7 ∈ x4 x8}.ncard ≤ (4 : ℕ)) → (∀ (x8 x9 : Fin (42 : ℕ)), ↑x8 < (21 : ℕ) → (21 : ℕ) ≤ ↑x9 → ¬x1.Adj x8 x9 → {x13 : Fin x2 | x8 ∈ x3 x13 ∨ x8 ∈ x4 x13 ∨ x9 ∈ x3 x13 ∨ x9 ∈ x4 x13}.ncard ≤ (6 : ℕ)) → (∀ (x9 : Finset (Fin (42 : ℕ))), (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → x10 ∈ x9 ∨ x11 ∈ x9) → (∀ x11 ⊆ x9, (∀ (x13 x14 : Fin (42 : ℕ)), x1.Adj x13 x14 → x13 ∈ x11 ∨ x14 ∈ x11) → x9 ⊆ x11) → ∃ (x12 : Finset (Fin x2)) (x13 : Finset (Fin x2)), Disjoint x12 x13 ∧ x12.biUnion x3 ∪ x13.biUnion x4 = x9) → (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → ∃ (x13 : Fin x2), x10 ∈ x3 x13 ∧ x11 ∈ x4 x13 ∨ x11 ∈ x3 x13 ∧ x10 ∈ x4 x13) → False
example : archived = CachedTarget := rfl
open SixCore (core)
open Cross
def Residual (K : Candidate) (f : V→OperandId 20) (S : Finset V) :=
  ExactP9MatchedIncidences.Residual K f S ∧
  ∀c, (core K.A K.B c).card=9 → (core K.A K.B (!c)).card=10 → edges (core K.A K.B c) (core K.A K.B (!c))=13 → (paired f).card=9 →
    (∃(U : Finset (OperandId 20)) (D : Packing (tagged f (!c)) (tagged f c) U), U.card=4 ∧
      (U.filter (fun s => (D.group s).card=3)).card=1 ∧ (U.filter (fun s => (D.group s).card=2)).card=3 ∧
        ∀p∈tagged f (!c),f (D.mate p)=f p) ∧ (let A:=core K.A K.B c; let B:=core K.A K.B (!c)
    (∀p∈tagged f (!c),1≤degree A p) ∧
      ((frequency A B 0=0 ∧ frequency A B 2=3 ∧ (wrong A B 1).card=3) ∨
       (frequency A B 0=1 ∧ frequency A B 2=4 ∧ (wrong A B 1).card=5)))
theorem fromArchive : archived ↔ ¬∃(K : Candidate) (f : V→OperandId 20) (S : Finset V), Residual K f S := by
  constructor
  · rintro goal ⟨K,_⟩
    exact goal 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none; apply ExactP9MatchedIncidences.fromArchive.mpr
    rintro ⟨K,f,S,g⟩
    have w := g.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    exact none ⟨K,f,S,g,fun c a b e k => ⟨exactBoundaryCrown K w.1 w.2.1 a b e k,crownProfile K w.1 w.2.1 a b e k⟩⟩
end Cached8101.ExactP9IncidenceCrown
#print axioms Cached8101.ExactP9IncidenceCrown.fromArchive
