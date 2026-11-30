import PEqualNP.Research.L_meta_8101.L_meta_8101_P14ActualWindow
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14NineClosed
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14FirmFrontier
namespace Cached8101.ExactP14SquareClosed
def archived : Prop :=
  have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]; ∀ (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))), x2 = (20 : ℕ) → (∀ (x6 : Fin x2), Disjoint (x3 x6) (x4 x6)) → (∀ (x7 : Fin (42 : ℕ)), {x8 : Fin x2 | x7 ∈ x3 x8 ∨ x7 ∈ x4 x8}.ncard ≤ (4 : ℕ)) → (∀ (x8 x9 : Fin (42 : ℕ)), ↑x8 < (21 : ℕ) → (21 : ℕ) ≤ ↑x9 → ¬x1.Adj x8 x9 → {x13 : Fin x2 | x8 ∈ x3 x13 ∨ x8 ∈ x4 x13 ∨ x9 ∈ x3 x13 ∨ x9 ∈ x4 x13}.ncard ≤ (6 : ℕ)) → (∀ (x9 : Finset (Fin (42 : ℕ))), (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → x10 ∈ x9 ∨ x11 ∈ x9) → (∀ x11 ⊆ x9, (∀ (x13 x14 : Fin (42 : ℕ)), x1.Adj x13 x14 → x13 ∈ x11 ∨ x14 ∈ x11) → x9 ⊆ x11) → ∃ (x12 : Finset (Fin x2)) (x13 : Finset (Fin x2)), Disjoint x12 x13 ∧ x12.biUnion x3 ∪ x13.biUnion x4 = x9) → (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → ∃ (x13 : Fin x2), x10 ∈ x3 x13 ∧ x11 ∈ x4 x13 ∨ x11 ∈ x3 x13 ∧ x10 ∈ x4 x13) → False
example : archived = CachedTarget := rfl
open Cross Cross.BlockBudget
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1500000

theorem squareFloor (K:Candidate) {f S} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (c:Bool)
    (a:(core K.A K.B c).card=10) (b:(core K.A K.B (!c)).card=10):
    16≤edges (core K.A K.B c) (core K.A K.B (!c)):=by
  have exclude (u:(core K.A K.B true).card=10) (v:(core K.A K.B false).card=10)
      (eq:edges (core K.A K.B true) (core K.A K.B false)=15):False:=by
    obtain ⟨k,win⟩:=Hall.fromReal K ho pref tight u v eq
    exact Hall.noSquareWindow k win
  have low:15≤edges (core K.A K.B c) (core K.A K.B (!c)):=(fourBounds (c:=c)
    (fun _ m=>mem_sameColor.mpr (coreMem.mp m).1) (fun _ m=>mem_sameColor.mpr (coreMem.mp m).1)).2.2.2 a b
  suffices not15:edges (core K.A K.B c) (core K.A K.B (!c))≠15 by omega
  intro h; cases c
  · exact exclude b a ((symmetric _ _).trans h)
  · exact exclude a b h

def OtherWindow (K:Candidate) (f:V→OperandId 20):Prop:=
  ∀c b,(paired f).card=8 → (pureSigns K f c).card=3 → (pureSigns K f (!c)).card=3 →
    (core K.A K.B c).card=9 → (core K.A K.B (!c)).card=b → (b=9 ∨ b=10) →
    edges (core K.A K.B c) (core K.A K.B (!c))=9+b-4 → actual K f c∈frontierFinal b

def Residual (K:Candidate) (f:V→OperandId 20) (S:Finset V):Prop:=
  ExactP14Five.Residual K f S ∧ OtherWindow K f ∧ ∀c, (core K.A K.B c).card=10 → (core K.A K.B (!c)).card=10 →
    16≤edges (core K.A K.B c) (core K.A K.B (!c))
theorem fromArchive : archived ↔ ¬∃(K:Candidate) (f:V→OperandId 20) (S:Finset V), Residual K f S:=by
  constructor
  · rintro goal ⟨K,_⟩
    exact goal 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none;apply ExactP14Five.fromArchive.mpr
    rintro ⟨K,f,S,g⟩
    obtain ⟨o,p,t⟩:=g.1.1.1
    exact none ⟨K,f,S,g,fun c _ => frontierFirm K o p c,squareFloor K o p t⟩
end Cached8101.ExactP14SquareClosed
#print axioms Cached8101.ExactP14SquareClosed.squareFloor
#print axioms Cached8101.ExactP14SquareClosed.fromArchive
