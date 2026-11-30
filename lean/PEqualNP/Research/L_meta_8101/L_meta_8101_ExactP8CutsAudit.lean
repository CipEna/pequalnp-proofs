import PEqualNP.Research.L_meta_8101.L_meta_8101_ExactP7PlaneAudit
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Unital
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8FullEnergy
namespace Cached8101.ExactP8CutsAudit
def archived : Prop :=
  have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]; ∀ (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))), x2 = (20 : ℕ) → (∀ (x6 : Fin x2), Disjoint (x3 x6) (x4 x6)) → (∀ (x7 : Fin (42 : ℕ)), {x8 : Fin x2 | x7 ∈ x3 x8 ∨ x7 ∈ x4 x8}.ncard ≤ (4 : ℕ)) → (∀ (x8 x9 : Fin (42 : ℕ)), ↑x8 < (21 : ℕ) → (21 : ℕ) ≤ ↑x9 → ¬x1.Adj x8 x9 → {x13 : Fin x2 | x8 ∈ x3 x13 ∨ x8 ∈ x4 x13 ∨ x9 ∈ x3 x13 ∨ x9 ∈ x4 x13}.ncard ≤ (6 : ℕ)) → (∀ (x9 : Finset (Fin (42 : ℕ))), (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → x10 ∈ x9 ∨ x11 ∈ x9) → (∀ x11 ⊆ x9, (∀ (x13 x14 : Fin (42 : ℕ)), x1.Adj x13 x14 → x13 ∈ x11 ∨ x14 ∈ x11) → x9 ⊆ x11) → ∃ (x12 : Finset (Fin x2)) (x13 : Finset (Fin x2)), Disjoint x12 x13 ∧ x12.biUnion x3 ∪ x13.biUnion x4 = x9) → (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → ∃ (x13 : Fin x2), x10 ∈ x3 x13 ∧ x11 ∈ x4 x13 ∨ x11 ∈ x3 x13 ∧ x10 ∈ x4 x13) → False
example : archived = CachedTarget := rfl
open SixCore (core coreMem)
def CutWindow (K : Candidate) (f : V→OperandId 20) (S : Finset V) :=
  ExactP7PlaneAudit.PlaneWindow K f S ∧
  (∀c (I : Finset V) (C : Cross.Chart f c I) (L R : Finset V), L⊆I → R⊆I →
    (∀i∈L,∀j∈L,¬C.recip i j) → (∀i∈R,∀j∈R,¬C.recip i j) → (∀i∈L,∀j∈R,¬C.arc i j) →
    L.card+R.card+(paired f).card+2≤(core K.A K.B c).card+(core K.A K.B (!c)).card) ∧
  ∀c, let A:=core K.A K.B c; let B:=core K.A K.B (!c)
    (A.card=9 → B.card=10 → Cross.edges A B=12 → (paired f).card≤8) ∧
    (A.card=9 → B.card=9 → (paired f).card=9 → Cross.mixed K f c=∅ → 18≤Cross.edges A B)

theorem fromArchive : archived ↔ ¬∃(K : Candidate) (f : V→OperandId 20) (S : Finset V), CutWindow K f S := by
  constructor
  · rintro goal ⟨K,_⟩
    exact goal 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none; apply ExactP7PlaneAudit.fromArchive.mpr
    rintro ⟨K,f,S,g⟩
    have w := g.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    refine none ⟨K,f,S,g,fun _ _ C _ _ => C.cutBudget K w.1 w.2.1,?_⟩
    exact fun _ => ⟨Cross.twelveAtMostEight K w.1 w.2.1,Cross.nineFullEnergy K w.1 w.2.1⟩
end Cached8101.ExactP8CutsAudit
#print axioms Cached8101.ExactP8CutsAudit.fromArchive
