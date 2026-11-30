import PEqualNP.Research.L_meta_8101.L_meta_8101_ExactP13PairedFringe
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13FinishSix
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13SquareView
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13SixPaired
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13ElevenMatching
namespace Cached8101.ExactP13SingleWindow
def archived : Prop :=
  have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]; ∀ (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))), x2 = (20 : ℕ) → (∀ (x6 : Fin x2), Disjoint (x3 x6) (x4 x6)) → (∀ (x7 : Fin (42 : ℕ)), {x8 : Fin x2 | x7 ∈ x3 x8 ∨ x7 ∈ x4 x8}.ncard ≤ (4 : ℕ)) → (∀ (x8 x9 : Fin (42 : ℕ)), ↑x8 < (21 : ℕ) → (21 : ℕ) ≤ ↑x9 → ¬x1.Adj x8 x9 → {x13 : Fin x2 | x8 ∈ x3 x13 ∨ x8 ∈ x4 x13 ∨ x9 ∈ x3 x13 ∨ x9 ∈ x4 x13}.ncard ≤ (6 : ℕ)) → (∀ (x9 : Finset (Fin (42 : ℕ))), (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → x10 ∈ x9 ∨ x11 ∈ x9) → (∀ x11 ⊆ x9, (∀ (x13 x14 : Fin (42 : ℕ)), x1.Adj x13 x14 → x13 ∈ x11 ∨ x14 ∈ x11) → x9 ⊆ x11) → ∃ (x12 : Finset (Fin x2)) (x13 : Finset (Fin x2)), Disjoint x12 x13 ∧ x12.biUnion x3 ∪ x13.biUnion x4 = x9) → (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → ∃ (x13 : Fin x2), x10 ∈ x3 x13 ∧ x11 ∈ x4 x13 ∨ x11 ∈ x3 x13 ∧ x10 ∈ x4 x13) → False
example : archived = CachedTarget := rfl
open Cross Cross.BlockBudget
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1500000

theorem window (K:Candidate) {f S} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (c:Bool)
    (a:(core K.A K.B c).card=10) (b:(core K.A K.B (!c)).card=10)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15):
    (paired f).card=7 ∧ SquarePairs K f c ∧ actual K f c∈sevenLeft ∧ Allowed K f c 1 ∧ Allowed K f (!c) 1:=by
  obtain ⟨pr,rest⟩:=(ExactP13PairedFringe.window K ho pref tight c).1 a b e
  rcases rest with ⟨k,_⟩|⟨k,ok⟩
  · exact (sixImpossible K ho pref tight c k a b e pr).elim
  · exact ⟨k,pr,ok⟩
def Window (K:Candidate) (f:V→OperandId 20) (c:Bool):Prop:=
  let A:=core K.A K.B c;let B:=core K.A K.B (!c)
  A.card=10 → B.card=10 → edges A B=15 → (paired f).card=7 ∧ SquarePairs K f c ∧ actual K f c∈sevenLeft ∧ Allowed K f c 1 ∧ Allowed K f (!c) 1
def Residual (K:Candidate) (f:V→OperandId 20) (S:Finset V):Prop:=
  ExactP13PairedFringe.Residual K f S ∧ ∀c,Window K f c
theorem fromArchive : archived ↔ ¬∃(K:Candidate) (f:V→OperandId 20) (S:Finset V), Residual K f S:=by
  constructor
  · rintro goal ⟨K,_⟩
    exact goal 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none;apply ExactP13PairedFringe.fromArchive.mpr
    rintro ⟨K,f,S,g⟩
    have w := g.1
    exact none ⟨K,f,S,g,window K w.1 w.2.1 w.2.2⟩
end Cached8101.ExactP13SingleWindow
#print axioms Cached8101.ExactP13SingleWindow.fromArchive
