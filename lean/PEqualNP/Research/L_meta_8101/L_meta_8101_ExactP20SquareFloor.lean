import PEqualNP.Research.L_meta_8101.L_meta_8101_ExactP20SevenWindow
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20SevenSweep
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Transfer
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20CrossSizePencils
namespace Cached8101.ExactP20SquareFloor
def archived : Prop :=
  have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]; ∀ (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))), x2 = (20 : ℕ) → (∀ (x6 : Fin x2), Disjoint (x3 x6) (x4 x6)) → (∀ (x7 : Fin (42 : ℕ)), {x8 : Fin x2 | x7 ∈ x3 x8 ∨ x7 ∈ x4 x8}.ncard ≤ (4 : ℕ)) → (∀ (x8 x9 : Fin (42 : ℕ)), ↑x8 < (21 : ℕ) → (21 : ℕ) ≤ ↑x9 → ¬x1.Adj x8 x9 → {x13 : Fin x2 | x8 ∈ x3 x13 ∨ x8 ∈ x4 x13 ∨ x9 ∈ x3 x13 ∨ x9 ∈ x4 x13}.ncard ≤ (6 : ℕ)) → (∀ (x9 : Finset (Fin (42 : ℕ))), (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → x10 ∈ x9 ∨ x11 ∈ x9) → (∀ x11 ⊆ x9, (∀ (x13 x14 : Fin (42 : ℕ)), x1.Adj x13 x14 → x13 ∈ x11 ∨ x14 ∈ x11) → x9 ⊆ x11) → ∃ (x12 : Finset (Fin x2)) (x13 : Finset (Fin x2)), Disjoint x12 x13 ∧ x12.biUnion x3 ∪ x13.biUnion x4 = x9) → (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → ∃ (x13 : Fin x2), x10 ∈ x3 x13 ∧ x11 ∈ x4 x13 ∨ x11 ∈ x3 x13 ∧ x10 ∈ x4 x13) → False
example : archived = CachedTarget := rfl
open Cross Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns paired actual
set_option maxHeartbeats 1500000





def Residual (K:Candidate) (f:V→OperandId 20) (S:Finset V):Prop:=
  ExactP20SevenWindow.Residual K f S ∧ ∀c,(core K.A K.B c).card=9 → (core K.A K.B (!c)).card=9 →
    17≤edges (core K.A K.B c) (core K.A K.B (!c))
theorem fromArchive:archived ↔ ¬∃(K:Candidate) (f:V→OperandId 20) (S:Finset V),Residual K f S:=by
  constructor
  · rintro goal ⟨K,_⟩;exact goal 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none;apply ExactP20SevenWindow.fromArchive.mpr
    rintro ⟨K,f,S,g⟩
    obtain ⟨o,p,t⟩:=g.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    apply none ⟨K,f,S,g,?_⟩
    intro c a b
    have floor:ExactP18SixteenFloor.Residual K f S:=g.1.1.1.1.1.1.1
    have low:=floor.2 c
    by_contra! bad
    obtain ⟨k,h,j,type,ds⟩:=g.2 c a b (by omega)
    have contain:∀d∈ExactP20SevenWindow.seven,d∈Owners20.Seven.SevenSweep.covered:=by decide +kernel
    exact Owners20.Seven.SevenSweep.exclude o p t k a b h j type (contain _ ds)
theorem squareFloor {K f S} (g:Residual K f S) (c) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9):
    17≤edges (core K.A K.B c) (core K.A K.B (!c)):=g.2 c a b

/-- This exclusion transfers directly to a two-pure shore of arbitrary size. -/
theorem crossSizeEight {K f S} (g:Residual K f S) {c}
    (k:(paired f).card=8) (b:(core K.A K.B (!c)).card=9)
    (l:(pureSigns K f c).card=2) (r:(pureSigns K f (!c)).card=3)
    (tp:countTypes K f c=⟨1,0,0⟩) (z:(actual K f c).z=14)
    (x:(actual K f c).x=0) (y:(actual K f c).y≤1):False:=by
  obtain ⟨o,p,t⟩:=g.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  exact Owners20.crossSizeDormant o p t k b l r tp z x y
end Cached8101.ExactP20SquareFloor
#print axioms Cached8101.ExactP20SquareFloor.fromArchive
#print axioms Cached8101.ExactP20SquareFloor.squareFloor
#print axioms Cached8101.ExactP20SquareFloor.crossSizeEight
