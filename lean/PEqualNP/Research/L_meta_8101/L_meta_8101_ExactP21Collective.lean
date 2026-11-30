import PEqualNP.Research.L_meta_8101.L_meta_8101_ExactP20SquareFloor
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21CollectiveHolders
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21SizeTails
namespace Cached8101.ExactP21Collective
def archived : Prop :=
  have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]; ∀ (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))), x2 = (20 : ℕ) → (∀ (x6 : Fin x2), Disjoint (x3 x6) (x4 x6)) → (∀ (x7 : Fin (42 : ℕ)), {x8 : Fin x2 | x7 ∈ x3 x8 ∨ x7 ∈ x4 x8}.ncard ≤ (4 : ℕ)) → (∀ (x8 x9 : Fin (42 : ℕ)), ↑x8 < (21 : ℕ) → (21 : ℕ) ≤ ↑x9 → ¬x1.Adj x8 x9 → {x13 : Fin x2 | x8 ∈ x3 x13 ∨ x8 ∈ x4 x13 ∨ x9 ∈ x3 x13 ∨ x9 ∈ x4 x13}.ncard ≤ (6 : ℕ)) → (∀ (x9 : Finset (Fin (42 : ℕ))), (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → x10 ∈ x9 ∨ x11 ∈ x9) → (∀ x11 ⊆ x9, (∀ (x13 x14 : Fin (42 : ℕ)), x1.Adj x13 x14 → x13 ∈ x11 ∨ x14 ∈ x11) → x9 ⊆ x11) → ∃ (x12 : Finset (Fin x2)) (x13 : Finset (Fin x2)), Disjoint x12 x13 ∧ x12.biUnion x3 ∪ x13.biUnion x4 = x9) → (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → ∃ (x13 : Fin x2), x10 ∈ x3 x13 ∧ x11 ∈ x4 x13 ∨ x11 ∈ x3 x13 ∧ x10 ∈ x4 x13) → False
example : archived = CachedTarget := rfl
open Cross Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns paired actual
set_option maxHeartbeats 1500000





open Cross.BlockBudget.Front21

open ProfileRoute (h v)
open Restricted (omissions)
def occupied (K:Candidate) (f:V→OperandId 20):Prop:=∀c r (R:ProfileRoute K f c) (F:FreeRoute K f c R),
    (∀z∈core K.A K.B c,degree (core K.A K.B (!c)) z≤r) →
    (∑s∈unpairedCoreSigns K f (!c),(core K.A K.B (!c)∩vertices K.A K.B s).card)≤
      ∑s∈freeFor K f c,v K f c s * slots F r s
def tailWindow (K:Candidate) (f:V→OperandId 20):Prop:=∀c (R:ProfileRoute K f c),
  let a:=(core K.A K.B c).card;let b:=(core K.A K.B (!c)).card
  ((a=9 ∧ b=10) ∨ (a=9 ∧ b=11) ∨ (a=10 ∧ b=10)) →
    edges (core K.A K.B c) (core K.A K.B (!c))=16 →
    (∑s∈labelsAll K f c,R.n s*(h K f c s-1+v K f c s-2))+
      (∑s∈unpairedCoreSigns K f c,((omissions K c s).card-2))≤tailFor a b
theorem bounds {K f} (o:∀u,Owns K.A K.B u (f u)) (p:PrefersSingles K.A K.B f):
    occupied K f ∧ tailWindow K f:=by
  constructor
  · intro c r R F cap;exact collectiveHolders F o p cap
  · intro c R;dsimp only;intro sizes e
    have geo:=sizeTails (A:=core K.A K.B c) (B:=core K.A K.B (!c))
      (fun _ hm=>mem_sameColor.mpr (SixCore.coreMem.mp hm).1) (fun _ hm=>mem_sameColor.mpr (SixCore.coreMem.mp hm).1)
      rfl rfl e sizes
    exact (primaryOwnerTail R o p 2).trans geo.1
def Residual (K:Candidate) (f:V→OperandId 20) (S:Finset V):Prop:=
  ExactP20SquareFloor.Residual K f S ∧ (occupied K f ∧ tailWindow K f)
theorem fromArchive:archived ↔ ¬∃(K:Candidate) (f:V→OperandId 20) (S:Finset V),Residual K f S:=by
  constructor
  · rintro goal ⟨K,_⟩;exact goal 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro no;apply ExactP20SquareFloor.fromArchive.mpr
    rintro ⟨K,f,S,g⟩
    obtain ⟨o,p,t⟩:=g.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    exact no ⟨K,f,S,g,bounds o p⟩
end Cached8101.ExactP21Collective
#print axioms Cached8101.ExactP21Collective.fromArchive
