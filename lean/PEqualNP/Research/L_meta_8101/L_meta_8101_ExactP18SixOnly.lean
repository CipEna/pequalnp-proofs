import PEqualNP.Research.L_meta_8101.L_meta_8101_ExactP17SquareAssignments
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18SevenClosed
namespace Cached8101.ExactP18SixOnly
def archived : Prop :=
  have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]; ∀ (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))), x2 = (20 : ℕ) → (∀ (x6 : Fin x2), Disjoint (x3 x6) (x4 x6)) → (∀ (x7 : Fin (42 : ℕ)), {x8 : Fin x2 | x7 ∈ x3 x8 ∨ x7 ∈ x4 x8}.ncard ≤ (4 : ℕ)) → (∀ (x8 x9 : Fin (42 : ℕ)), ↑x8 < (21 : ℕ) → (21 : ℕ) ≤ ↑x9 → ¬x1.Adj x8 x9 → {x13 : Fin x2 | x8 ∈ x3 x13 ∨ x8 ∈ x4 x13 ∨ x9 ∈ x3 x13 ∨ x9 ∈ x4 x13}.ncard ≤ (6 : ℕ)) → (∀ (x9 : Finset (Fin (42 : ℕ))), (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → x10 ∈ x9 ∨ x11 ∈ x9) → (∀ x11 ⊆ x9, (∀ (x13 x14 : Fin (42 : ℕ)), x1.Adj x13 x14 → x13 ∈ x11 ∨ x14 ∈ x11) → x9 ⊆ x11) → ∃ (x12 : Finset (Fin x2)) (x13 : Finset (Fin x2)), Disjoint x12 x13 ∧ x12.biUnion x3 ∪ x13.biUnion x4 = x9) → (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → ∃ (x13 : Fin x2), x10 ∈ x3 x13 ∧ x11 ∈ x4 x13 ∨ x11 ∈ x3 x13 ∧ x10 ∈ x4 x13) → False
example : archived = CachedTarget := rfl
open Cross Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns paired actual
set_option maxHeartbeats 1500000

def Residual (K:Candidate) (f:V→OperandId 20) (S:Finset V):Prop:=
  ExactP17SquareAssignments.Residual K f S ∧ ∀c,
    edges (core K.A K.B c) (core K.A K.B (!c))=15 →
      (paired f).card=6 ∧ (actual K f c=⟨6,3,3,3⟩ ∨ actual K f c=⟨7,3,3,2⟩)

theorem fromArchive:archived ↔ ¬∃(K:Candidate) (f:V→OperandId 20) (S:Finset V),Residual K f S:=by
  constructor
  · rintro goal ⟨K,_⟩;exact goal 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none;apply ExactP17SquareAssignments.fromArchive.mpr
    rintro ⟨K,f,S,g⟩
    obtain ⟨o,p,t⟩:=g.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    apply none ⟨K,f,S,g,?_⟩
    intro c e;obtain ⟨a,b⟩:=g.1.2 c e
    obtain ⟨ty,pure,opp,signs,mem,_⟩:=g.2 c e
    rcases signs with six|seven
    · refine ⟨six,?_⟩
      rw [six] at mem
      have alt:actual K f c=⟨6,3,3,3⟩ ∨ actual K f c=⟨7,3,3,2⟩ ∨ actual K f c=SqBare17.isolated:=by
        simpa only [Cert17.finalShapes,if_pos,reduceCtorEq,List.mem_cons,List.not_mem_nil,or_false] using mem
      rcases alt with h|h|h
      · exact .inl h
      · exact .inr h
      · have count:=partsCount K o c
        exact (Fringe18.noIsolated o p six a pure (by omega) h).elim
    · rw [seven] at mem ty
      have data:Fringe18.offered (actual K f c):=by
        simpa only [Fringe18.offered,Cert17.finalShapes,if_neg (by decide : ¬7=6),if_pos, List.mem_cons,List.not_mem_nil,or_false] using mem
      exact (Fringe18.sevenClosed o p t seven a b pure opp ty data).elim
end Cached8101.ExactP18SixOnly
#print axioms Cached8101.ExactP18SixOnly.fromArchive
