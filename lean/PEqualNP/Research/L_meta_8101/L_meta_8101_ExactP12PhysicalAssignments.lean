import PEqualNP.Research.L_meta_8101.L_meta_8101_ExactP11BlockedRoutes
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12MainAllocation
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Frontiers
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12TrianglePacking
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Deficit
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12TwoBlockers
namespace Cached8101.ExactP12PhysicalAssignments
def archived : Prop :=
  have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]; ∀ (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))), x2 = (20 : ℕ) → (∀ (x6 : Fin x2), Disjoint (x3 x6) (x4 x6)) → (∀ (x7 : Fin (42 : ℕ)), {x8 : Fin x2 | x7 ∈ x3 x8 ∨ x7 ∈ x4 x8}.ncard ≤ (4 : ℕ)) → (∀ (x8 x9 : Fin (42 : ℕ)), ↑x8 < (21 : ℕ) → (21 : ℕ) ≤ ↑x9 → ¬x1.Adj x8 x9 → {x13 : Fin x2 | x8 ∈ x3 x13 ∨ x8 ∈ x4 x13 ∨ x9 ∈ x3 x13 ∨ x9 ∈ x4 x13}.ncard ≤ (6 : ℕ)) → (∀ (x9 : Finset (Fin (42 : ℕ))), (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → x10 ∈ x9 ∨ x11 ∈ x9) → (∀ x11 ⊆ x9, (∀ (x13 x14 : Fin (42 : ℕ)), x1.Adj x13 x14 → x13 ∈ x11 ∨ x14 ∈ x11) → x9 ⊆ x11) → ∃ (x12 : Finset (Fin x2)) (x13 : Finset (Fin x2)), Disjoint x12 x13 ∧ x12.biUnion x3 ∪ x13.biUnion x4 = x9) → (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → ∃ (x13 : Fin x2), x10 ∈ x3 x13 ∧ x11 ∈ x4 x13 ∨ x11 ∈ x3 x13 ∧ x10 ∈ x4 x13) → False
example : archived = CachedTarget := rfl
open SixCore (core coreMem taggedInCore)
open Cross Cross.BlockBudget
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1000000
def Window (K:Candidate) (f:V→OperandId 20) (c:Bool):Prop:=
  let A:=core K.A K.B c; let B:=core K.A K.B (!c)
  let k:=(paired f).card;let p:=(pureSigns K f c).card;let q:=(pureSigns K f (!c)).card
  let e:=edges A B;let D:=actual K f c
  (A.card=10 → B.card=10 → e=15 → p≤q → D∈twelveRest k p q ∧ (k=8 → p=2 ∧ q=2 ∧ D≠central)) ∧
  (k=8 → p=3 → q=3 → ScoreFloor D ∧ ((B.card=9 ∨ B.card=10) → A.card=9 → e=9+B.card-4 → D∈frontList B.card)) ∧
  (∀R:ProfileRoute K f c, (A.card=10 → B.card=10 → e=15 → R.toPacking.triples.card≤1) ∧
    ∀F:FreeRoute K f c R,(∑s∈freeFor K f c,(F.t s-FreeRoute.g K f c s))≤D.y)
theorem window (K:Candidate) {f} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    {S} (tight:Matching.TightSet K (paired f).card S) (c:Bool) : Window K f c:=by
  refine ⟨fun a b e sort=>⟨square15Coarse K ho pref tight c a b e sort,fun k=>squareEightSorted K ho pref tight c k a b e sort⟩,
    fun k p q=>⟨eightFloor K ho pref c k p q,fun pick a e=>frontierEight K ho pref c k p q a rfl pick e⟩,?_⟩
  intro R
  exact ⟨fun a b e => R.toPacking.atMostOneTriple (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1)
      (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) (taggedInCore ho pref c) (taggedInCore ho pref (!c)) a b e,
    fun F=>F.missingAssignments ho pref⟩
def TwoBlockers (K:Candidate):Prop:=
  ∀(p:V) (I:Finset V) (s t:OperandId 20), (∀x∈I,∀y∈I,¬plane.Adj x y) → p∉I →
    (∀j∈positions K.A K.B p,j≠s → j≠t → ∃x∈I,x∈vertices K.A K.B j) →
    (usableBlockers K p I s).card≤1 ∨ (usableBlockers K p I t).card≤1
def Residual (K:Candidate) (f:V→OperandId 20) (S:Finset V):Prop:=
  ExactP11BlockedRoutes.Residual K f S ∧ TwoBlockers K ∧ ∀c,Window K f c
theorem fromArchive : archived ↔ ¬∃(K:Candidate) (f:V→OperandId 20) (S:Finset V), Residual K f S:=by
  constructor
  · rintro goal ⟨K,_⟩
    exact goal 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none; apply ExactP11BlockedRoutes.fromArchive.mpr
    rintro ⟨K,f,S,g⟩
    have w := g.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    exact none ⟨K,f,S,g,fun _ _ _ _ i o b=>lastTwoSingleton K i o b,window K w.1 w.2.1 w.2.2.1.tight⟩
end Cached8101.ExactP12PhysicalAssignments
#print axioms Cached8101.ExactP12PhysicalAssignments.fromArchive
