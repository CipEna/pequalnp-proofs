import PEqualNP.Research.L_meta_8101.L_meta_8101_ExactP18SixteenFloor
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18NarrowCost
namespace Cached8101.ExactP18NarrowFringes
def archived : Prop :=
  have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]; ∀ (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))), x2 = (20 : ℕ) → (∀ (x6 : Fin x2), Disjoint (x3 x6) (x4 x6)) → (∀ (x7 : Fin (42 : ℕ)), {x8 : Fin x2 | x7 ∈ x3 x8 ∨ x7 ∈ x4 x8}.ncard ≤ (4 : ℕ)) → (∀ (x8 x9 : Fin (42 : ℕ)), ↑x8 < (21 : ℕ) → (21 : ℕ) ≤ ↑x9 → ¬x1.Adj x8 x9 → {x13 : Fin x2 | x8 ∈ x3 x13 ∨ x8 ∈ x4 x13 ∨ x9 ∈ x3 x13 ∨ x9 ∈ x4 x13}.ncard ≤ (6 : ℕ)) → (∀ (x9 : Finset (Fin (42 : ℕ))), (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → x10 ∈ x9 ∨ x11 ∈ x9) → (∀ x11 ⊆ x9, (∀ (x13 x14 : Fin (42 : ℕ)), x1.Adj x13 x14 → x13 ∈ x11 ∨ x14 ∈ x11) → x9 ⊆ x11) → ∃ (x12 : Finset (Fin x2)) (x13 : Finset (Fin x2)), Disjoint x12 x13 ∧ x12.biUnion x3 ∪ x13.biUnion x4 = x9) → (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → ∃ (x13 : Fin x2), x10 ∈ x3 x13 ∧ x11 ∈ x4 x13 ∨ x11 ∈ x3 x13 ∧ x10 ∈ x4 x13) → False
example : archived = CachedTarget := rfl
open Cross Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns paired actual
set_option maxHeartbeats 1500000

def Residual (K:Candidate) (f:V→OperandId 20) (S:Finset V):Prop:=
  ExactP18SixteenFloor.Residual K f S ∧ ∀c,(paired f).card=6 →
    (pureSigns K f c).card=2 → (pureSigns K f (!c)).card=2 →
    let D:=actual K f c;let e:=edges (core K.A K.B c) (core K.A K.B (!c))
    (D.y≤2 → D.y=2 ∧ (fringe K f c).card≤D.w ∧ 9≤D.z ∧ 17≤e) ∧
    (e=16 → 3≤D.x ∧ 3≤D.y)

theorem fromArchive:archived ↔ ¬∃(K:Candidate) (f:V→OperandId 20) (S:Finset V),Residual K f S:=by
  constructor
  · rintro goal ⟨K,_⟩;exact goal 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none;apply ExactP18SixteenFloor.fromArchive.mpr
    rintro ⟨K,f,S,g⟩
    obtain ⟨o,p,t⟩:=g.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    apply none ⟨K,f,S,g,?_⟩
    intro c k l r
    let D:=actual K f c;let E:=edges (core K.A K.B c) (core K.A K.B (!c))
    have a:=coreNineFloor K o p t c;have b:=coreNineFloor K o p t (!c)
    have left:=Fringe18.narrowSeventeen o p k a b l r
    refine ⟨left,?_⟩
    intro eq
    have rr:(pureSigns K f (!(!c))).card=2:=by simpa only [Bool.not_not] using l
    have aa:9≤(core K.A K.B (!(!c))).card:=by simpa only [Bool.not_not] using a
    have right:=Fringe18.narrowSeventeen o p k b aa r rr
    constructor
    · by_contra! small
      have cut:=right (by rw [actualFlip];exact Nat.le_of_lt_succ small)
      have floor:=cut.2.2.2;rw [Bool.not_not,symmetric] at floor
      change E=16 at eq;change 17≤E at floor;omega
    · by_contra! small
      have floor:17≤E:=(left (Nat.le_of_lt_succ small)).2.2.2
      change E=16 at eq;omega
end Cached8101.ExactP18NarrowFringes
#print axioms Cached8101.ExactP18NarrowFringes.fromArchive
