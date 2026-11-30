import PEqualNP.Research.L_meta_8101.L_meta_8101_ExactP12PhysicalAssignments
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12ExteriorGeometry
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12SpecialSquare
namespace Cached8101.Cross.BlockBudget
set_option maxRecDepth 40000
set_option maxHeartbeats 1700000
def lowScoreCuts (k:Nat):List Caps:=
  if k=6 then [⟨5,3,3,4⟩,⟨4,3,3,5⟩,⟨4,3,4,4⟩,⟨4,3,5,3⟩,⟨4,4,3,4⟩,⟨4,5,3,3⟩]
  else if k=7 then [⟨8,1,1,5⟩] else []
theorem lowerSignCuts (K:Candidate) {f} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (c:Bool) (p:(pureSigns K f c).card=2) (q:(pureSigns K f (!c)).card=2):
    actual K f c∉lowScoreCuts (paired f).card:=by
  intro found
  have parts:=partsCount K ho c
  by_cases k:(paired f).card=6
  · have mixed:(mixed K f c).card=0:=by omega
    simp only [lowScoreCuts,k,ite_true,List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with a|a|a|a|a|a <;> exact cutScore K ho pref c 1 k p q mixed a (by decide +kernel)
  by_cases sev:(paired f).card=7
  · have mixed:(mixed K f c).card=1:=by omega
    have eq:lowScoreCuts (paired f).card=[⟨8,1,1,5⟩]:=by rw [sev] <;> rfl
    rw [eq,List.mem_singleton] at found
    exact cutScore K ho pref c 1 sev p q mixed found (by decide +kernel)
  simpa [lowScoreCuts,k,sev] using found
end Cached8101.Cross.BlockBudget

namespace Cached8101.ExactP12SignedAssignments
def archived : Prop :=
  have x1 : SimpleGraph (Fin (42 : ℕ)) := SimpleGraph.fromRel fun (x1 x2 : Fin (42 : ℕ)) => ↑x1 < (21 : ℕ) ∧ (21 : ℕ) ≤ ↑x2 ∧ (↑x2 + (21 : ℕ) - ↑x1) % (21 : ℕ) ∈ [(0 : ℕ), (5 : ℕ), (7 : ℕ), (17 : ℕ), (20 : ℕ)]; ∀ (x2 : ℕ) (x3 x4 : Fin x2 → Finset (Fin (42 : ℕ))), x2 = (20 : ℕ) → (∀ (x6 : Fin x2), Disjoint (x3 x6) (x4 x6)) → (∀ (x7 : Fin (42 : ℕ)), {x8 : Fin x2 | x7 ∈ x3 x8 ∨ x7 ∈ x4 x8}.ncard ≤ (4 : ℕ)) → (∀ (x8 x9 : Fin (42 : ℕ)), ↑x8 < (21 : ℕ) → (21 : ℕ) ≤ ↑x9 → ¬x1.Adj x8 x9 → {x13 : Fin x2 | x8 ∈ x3 x13 ∨ x8 ∈ x4 x13 ∨ x9 ∈ x3 x13 ∨ x9 ∈ x4 x13}.ncard ≤ (6 : ℕ)) → (∀ (x9 : Finset (Fin (42 : ℕ))), (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → x10 ∈ x9 ∨ x11 ∈ x9) → (∀ x11 ⊆ x9, (∀ (x13 x14 : Fin (42 : ℕ)), x1.Adj x13 x14 → x13 ∈ x11 ∨ x14 ∈ x11) → x9 ⊆ x11) → ∃ (x12 : Finset (Fin x2)) (x13 : Finset (Fin x2)), Disjoint x12 x13 ∧ x12.biUnion x3 ∪ x13.biUnion x4 = x9) → (∀ (x10 x11 : Fin (42 : ℕ)), x1.Adj x10 x11 → ∃ (x13 : Fin x2), x10 ∈ x3 x13 ∧ x11 ∈ x4 x13 ∨ x11 ∈ x3 x13 ∧ x10 ∈ x4 x13) → False
example : archived = CachedTarget := rfl
open Cross Cross.BlockBudget
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1500000

def Anchors (c:Bool) (A B:Finset V):Prop:=
  ∀{T M:Finset V} {J:Finset (OperandId 20)} (R:Packing T M J),T⊆A → M⊆B →
    ∀s,(R.group s).card=3 → ∀p∈R.group s,∀l∈(R.group s).image R.mate,2<degree B p → 2<degree A l → R.mate p=l
theorem anchors {A B:Finset V} {c} (a:A⊆sameColor c) (b:B⊆sameColor (!c)) (aa:A.card=10) (bb:B.card=10) (e:edges A B=15):Anchors c A B:=
  fun R ta mb _ h _ pm _ lm dp dl=>R.richMates a b ta mb aa bb e h pm lm dp dl

theorem noSecond (K:Candidate) {f S} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (c:Bool) (k:(paired f).card=8) (a:(core K.A K.B c).card=10)
    (b:(core K.A K.B (!c)).card=10) (e:edges (core K.A K.B c) (core K.A K.B (!c))=15)
    (p:(pureSigns K f c).card=2) (q:(pureSigns K f (!c)).card=2):actual K f c≠secondSquare:=by
  intro alloc;have part:=partsCount K ho c;obtain ⟨col,row⟩:=square15Degrees K c a b e
  exact noSecondTwo ⟨ho,pref,tight,k,a,b,p,q,by omega,alloc,fun i im=>(col i im).trans (by decide),fun i im=>(row i im).trans (by decide)⟩ e
def Window (K:Candidate) (f:V→OperandId 20) (c:Bool):Prop:=
  let A:=core K.A K.B c;let B:=core K.A K.B (!c);let k:=(paired f).card;let D:=actual K f c
  ((pureSigns K f c).card=2 → (pureSigns K f (!c)).card=2 → D∉lowScoreCuts k) ∧
  (A.card=10 → B.card=10 → edges A B=15 → k≤2*(freeFor K f c).card+1+D.y ∧ Anchors c A B) ∧
  (k=8 → A.card=10 → B.card=10 → edges A B=15 → (pureSigns K f c).card=2 → (pureSigns K f (!c)).card=2 → D≠secondSquare)
theorem window (K:Candidate) {f S} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (c:Bool) : Window K f c:=by
  exact ⟨lowerSignCuts K ho pref c,fun a b e=>⟨squareFreeCapacity K ho pref c a b e,anchors (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) a b e⟩,noSecond K ho pref tight c⟩
def Residual (K:Candidate) (f:V→OperandId 20) (S:Finset V):Prop:=
  ExactP12PhysicalAssignments.Residual K f S ∧ ∀c,Window K f c
theorem fromArchive : archived ↔ ¬∃(K:Candidate) (f:V→OperandId 20) (S:Finset V), Residual K f S:=by
  constructor
  · rintro goal ⟨K,_⟩
    exact goal 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none;apply ExactP12PhysicalAssignments.fromArchive.mpr
    rintro ⟨K,f,S,g⟩
    have w := g.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    exact none ⟨K,f,S,g,window K w.1 w.2.1 w.2.2.1.tight⟩
end Cached8101.ExactP12SignedAssignments
#print axioms Cached8101.ExactP12SignedAssignments.fromArchive
