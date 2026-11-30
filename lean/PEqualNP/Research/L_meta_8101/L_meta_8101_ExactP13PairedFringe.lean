import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101Owners
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13SquareView
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13SixPaired
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13ElevenMatching
namespace Cached8101.ExactP13PairedFringe
def archived : Prop :=
  have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]; ∀ (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))), x2 = (20 : ℕ) → (∀ (x6 : Fin x2), Disjoint (x3 x6) (x4 x6)) → (∀ (x7 : Fin (42 : ℕ)), {x8 : Fin x2 | x7 ∈ x3 x8 ∨ x7 ∈ x4 x8}.ncard ≤ (4 : ℕ)) → (∀ (x8 x9 : Fin (42 : ℕ)), ↑x8 < (21 : ℕ) → (21 : ℕ) ≤ ↑x9 → ¬x1.Adj x8 x9 → {x13 : Fin x2 | x8 ∈ x3 x13 ∨ x8 ∈ x4 x13 ∨ x9 ∈ x3 x13 ∨ x9 ∈ x4 x13}.ncard ≤ (6 : ℕ)) → (∀ (x9 : Finset (Fin (42 : ℕ))), (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → x10 ∈ x9 ∨ x11 ∈ x9) → (∀ x11 ⊆ x9, (∀ (x13 x14 : Fin (42 : ℕ)), x1.Adj x13 x14 → x13 ∈ x11 ∨ x14 ∈ x11) → x9 ⊆ x11) → ∃ (x12 : Finset (Fin x2)) (x13 : Finset (Fin x2)), Disjoint x12 x13 ∧ x12.biUnion x3 ∪ x13.biUnion x4 = x9) → (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → ∃ (x13 : Fin x2), x10 ∈ x3 x13 ∧ x11 ∈ x4 x13 ∨ x11 ∈ x3 x13 ∧ x10 ∈ x4 x13) → False
example : archived = CachedTarget := rfl
open Cross Cross.BlockBudget
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1500000

def Window (K:Candidate) (f:V→OperandId 20) (c:Bool):Prop:=
  let A:=core K.A K.B c;let B:=core K.A K.B (!c);let k:=(paired f).card;let D:=actual K f c
  (A.card=10 → B.card=10 → edges A B=15 →
    SquarePairs K f c ∧ ((k=6 ∧ D=⟨4,4,4,3⟩ ∧ ∃F:Shore K f c,patternSix F) ∨
      (k=7 ∧ D∈sevenLeft ∧ Allowed K f c 1 ∧ Allowed K f (!c) 1))) ∧
  (((A.card=10 ∧ B.card=11) ∨ (A.card=11 ∧ B.card=10)) → edges A B=17 → k≤2*(freeFor K f c).card+D.y)
theorem window (K:Candidate) {f S} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (c:Bool):Window K f c:=by
  refine ⟨?_,fun sz e=>tenElevenFreeCap ho pref sz e⟩
  intro a b e
  obtain ⟨k,both⟩:=squarePairs K ho pref tight c a b e
  obtain ⟨col,row⟩:=square15Degrees K c a b e
  have parts:=partsCount K ho c
  rcases both with ⟨pp,qq⟩
  refine ⟨⟨pp,qq⟩,?_⟩
  rcases k with six|sev
  · exact Or.inl ⟨six,sixPaired (D:=actual K f c) ⟨ho,pref,tight,six,a,b,pp,qq,by omega,rfl,fun i im=>(col i im).trans (by decide),fun i im=>(row i im).trans (by decide)⟩ e⟩
  · exact Or.inr ⟨sev,sevenState (D:=actual K f c) ⟨ho,pref,tight,sev,a,b,pp,qq,by omega,rfl,fun i im=>(col i im).trans (by decide),fun i im=>(row i im).trans (by decide)⟩ e⟩
def CoreData (K:Candidate) (f:V→OperandId 20) (S:Finset V):Prop:=
  (∀v,Owns K.A K.B v (f v)) ∧ PrefersSingles K.A K.B f ∧ Matching.TightSet K (paired f).card S
def Residual (K:Candidate) (f:V→OperandId 20) (S:Finset V):Prop:=CoreData K f S ∧ ∀c,Window K f c
theorem strengthen {R:Candidate→(V→OperandId 20)→Finset V→Prop}
    (prev:archived ↔ ¬∃K f S,R K f S) (hyp:∀K f S,R K f S→CoreData K f S):
    archived ↔ ¬∃K f S,R K f S ∧ ∀c,Window K f c:=by
  constructor
  · rintro goal ⟨K,f,S,h,_⟩;exact prev.mp goal ⟨K,f,S,h⟩
  · intro none;apply prev.mpr;rintro ⟨K,f,S,h⟩
    obtain ⟨o,p,t⟩:=hyp K f S h
    exact none ⟨K,f,S,h,window K o p t⟩
theorem fromArchive : archived ↔ ¬∃(K:Candidate) (f:V→OperandId 20) (S:Finset V), Residual K f S:=by
  constructor
  · rintro goal ⟨K,_⟩;exact goal 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none;apply ownerRemainder.mpr
    rintro ⟨K,f,S,ho,pref,geo,_⟩
    exact none ⟨K,f,S,⟨ho,pref,geo.tight⟩,window K ho pref geo.tight⟩
end Cached8101.ExactP13PairedFringe
#print axioms Cached8101.ExactP13PairedFringe.fromArchive
