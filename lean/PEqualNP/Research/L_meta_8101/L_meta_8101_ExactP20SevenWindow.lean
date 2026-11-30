import PEqualNP.Research.L_meta_8101.L_meta_8101_ExactP20SquareWindow
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20EightTriple
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20EightAsymmetric
namespace Cached8101.ExactP20SevenWindow
def archived : Prop :=
  have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]; ∀ (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))), x2 = (20 : ℕ) → (∀ (x6 : Fin x2), Disjoint (x3 x6) (x4 x6)) → (∀ (x7 : Fin (42 : ℕ)), {x8 : Fin x2 | x7 ∈ x3 x8 ∨ x7 ∈ x4 x8}.ncard ≤ (4 : ℕ)) → (∀ (x8 x9 : Fin (42 : ℕ)), ↑x8 < (21 : ℕ) → (21 : ℕ) ≤ ↑x9 → ¬x1.Adj x8 x9 → {x13 : Fin x2 | x8 ∈ x3 x13 ∨ x8 ∈ x4 x13 ∨ x9 ∈ x3 x13 ∨ x9 ∈ x4 x13}.ncard ≤ (6 : ℕ)) → (∀ (x9 : Finset (Fin (42 : ℕ))), (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → x10 ∈ x9 ∨ x11 ∈ x9) → (∀ x11 ⊆ x9, (∀ (x13 x14 : Fin (42 : ℕ)), x1.Adj x13 x14 → x13 ∈ x11 ∨ x14 ∈ x11) → x9 ⊆ x11) → ∃ (x12 : Finset (Fin x2)) (x13 : Finset (Fin x2)), Disjoint x12 x13 ∧ x12.biUnion x3 ∪ x13.biUnion x4 = x9) → (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → ∃ (x13 : Fin x2), x10 ∈ x3 x13 ∧ x11 ∈ x4 x13 ∨ x11 ∈ x3 x13 ∧ x10 ∈ x4 x13) → False
example : archived = CachedTarget := rfl
open Cross Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns paired actual
set_option maxHeartbeats 1500000





open Owners20
def seven:List Caps:=window.filterMap (fun g=>if g.1=7 then some g.2.2.2.2 else none)
def Residual (K:Candidate) (f:V→OperandId 20) (S:Finset V):Prop:=
  ExactP20SquareWindow.Residual K f S ∧ ∀c,
    (core K.A K.B c).card=9 → (core K.A K.B (!c)).card=9 →
    edges (core K.A K.B c) (core K.A K.B (!c))=16 →
    (paired f).card=7 ∧ (pureSigns K f c).card=2 ∧ (pureSigns K f (!c)).card=2 ∧
      countTypes K f c=⟨0,0,1⟩ ∧ actual K f c∈seven
theorem sorted {K f S c} (o:∀p,Owns K.A K.B p (f p)) (p:PrefersSingles K.A K.B f)
    (t:Matching.TightSet K (paired f).card S) (g:ExactP20SquareWindow.Residual K f S)
    (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=16)
    (ord:(pureSigns K f c).card≤(pureSigns K f (!c)).card):
    (paired f).card=7 ∧ (pureSigns K f c).card=2 ∧ (pureSigns K f (!c)).card=2 ∧
      countTypes K f c=⟨0,0,1⟩ ∧ actual K f c∈seven:=by
  let test (r:Family):Prop:=
    (r.1=7 ∧ r.2.1=2 ∧ r.2.2.1=2 ∧ r.2.2.2.1=⟨0,0,1⟩ ∧ r.2.2.2.2∈seven) ∨
    (r.1=8 ∧ r.2.1=2 ∧ r.2.2.1=3 ∧ r.2.2.2.1=⟨1,0,0⟩ ∧ r.2.2.2.2=⟨14,0,1,1⟩) ∨
    (r.1=8 ∧ r.2.1=3 ∧ r.2.2.1=3 ∧ (1<r.2.2.2.2.w ∨ r.2.2.2.2∈Single.small))
  have tab:∀u∈window,test u:=by unfold test;decide +kernel
  rcases tab _ (g.2 c a b e ord) with good|⟨hc,hp,hq,tt,dd⟩|⟨hc,hp,hq,dd⟩
  · exact good
  · exact (eightAsymmetric o p t hc a b hp hq tt dd).elim
  · exact (Single.eightTriple o p hc a b hp hq dd).elim
theorem fromArchive:archived ↔ ¬∃(K:Candidate) (f:V→OperandId 20) (S:Finset V),Residual K f S:=by
  constructor
  · rintro goal ⟨K,_⟩;exact goal 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none;apply ExactP20SquareWindow.fromArchive.mpr
    rintro ⟨K,f,S,g⟩
    obtain ⟨o,p,t⟩:=g.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    apply none ⟨K,f,S,g,?_⟩
    intro c a b e
    apply sorted o p t g a b e
    by_contra! bad
    have bb:(core K.A K.B (!(!c))).card=9:=by simpa only [Bool.not_not] using a
    have ee:edges (core K.A K.B (!c)) (core K.A K.B (!(!c)))=16:=by rw [Bool.not_not,symmetric];exact e
    obtain ⟨_,f1,f2,_⟩:=sorted o p t g b bb ee (by simpa only [Bool.not_not] using bad.le)
    simp only [Bool.not_not] at f2;omega
end Cached8101.ExactP20SevenWindow
#print axioms Cached8101.ExactP20SevenWindow.fromArchive
