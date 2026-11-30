import PEqualNP.Research.L_meta_8101.L_meta_8101_P9ParityFamily
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7Histograms
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 850000
theorem exceptionWeights {A : Finset V} {c : Bool} (ap : A⊆sameColor c) :
    let s:=(exceptions A c).card
    s=0 ∨ s=8 ∨ s=12 ∨ s=16 := by
  let E:=exceptions A c; let X:=sameColor c
  have ec : E⊆sameColor (!c):=Finset.filter_subset _ _
  have ep : edges E X=5*E.card:=by simpa only [Bool.not_not] using total ec
  have small (v) (vm : v∈X) : degree E v≤4:=by
    have d:=maxDegree E v
    have q:=Nat.even_iff.mp (evenExceptionDegree ap (mem_sameColor.mp vm))
    change degree E v%2=0 at q; omega
  have sum:=Finset.sum_le_sum small; rw [Finset.sum_const,smul_eq_mul] at sum
  change edges E X≤X.card*4 at sum
  have size : X.card=21:=(by decide : ∀d,(sameColor d).card=21) c
  have prev:=exceptionGap ap
  change E.card%4=0 ∧ (E=∅ ∨ 8≤E.card) at prev
  change E.card=0 ∨ E.card=8 ∨ E.card=12 ∨ E.card=16
  rcases prev.2 with eq|lo
  · simp [eq]
  · omega

/-- Every point omitted from an opposite core has a five-line pencil. The
complement restores exactly the missing incidence term in the density bound. -/
theorem complementEdges {A B : Finset V} {c : Bool} (ap : A⊆sameColor c) (bp : B⊆sameColor (!c)) :
    let X:=sameColor c \ A; let Y:=sameColor (!c) \ B
    edges A B+5*21=5*(A.card+B.card)+edges X Y := by
  let X:=sameColor c \ A; let Y:=sameColor (!c) \ B
  have partition : edges A Y+edges A B=5*A.card:=(Finset.sum_sdiff bp).trans (total ap)
  have xp : X⊆sameColor c:=Finset.sdiff_subset
  have xc : X.card+A.card=21:=(Finset.card_sdiff_add_card_eq_card ap).trans ((by decide : ∀d,(sameColor d).card=21) c)
  have xpart : edges X Y+edges X B=5*X.card:=(Finset.sum_sdiff bp).trans (total xp)
  have bx : edges X B+edges A B=5*B.card:=by
    rw [symmetric X B,symmetric A B]
    have all : edges B (sameColor c)=5*B.card:=by simpa only [Bool.not_not] using total bp
    exact (Finset.sum_sdiff (f:=degree B) ap).trans all
  change edges A B+5*21=5*(A.card+B.card)+edges X Y
  omega

/-- The six frequency counts and all supporting inequalities for choosing
the b cheapest degrees. This holds simultaneously for arbitrary selected lines. -/
theorem histogramSelection {A B : Finset V} {c} (ap : A⊆sameColor c) (bp : B⊆sameColor (!c)) :
    let L:=sameColor (!c); let h:=frequency A L
    (h 0+h 1+h 2+h 3+h 4+h 5=21 ∧ h 1+2*h 2+3*h 3+4*h 4+5*h 5=5*A.card ∧
      h 2+3*h 3+6*h 4+10*h 5=A.card.choose 2) ∧
    (∀j : Fin 6,j.val*B.card≤edges A B+∑d∈Finset.range 6,h d*(j.val-d)) ∧
    (let w:=∑d∈Finset.range 6,h d*(if d%2≠A.card%2 then 1 else 0)
     w=0 ∨ w=8 ∨ w=12 ∨ w=16) := by
  classical
  let L:=sameColor (!c); let h:=frequency A L
  have eq:=histEquations A L
  have s : L.card=21:=(by decide : ∀d,(sameColor d).card=21) _
  have e : edges A L=5*A.card:=total ap
  have t : pairSum A L=A.card.choose 2:=totalPairs ap
  dsimp only at eq ⊢; refine ⟨⟨eq.1.trans s,eq.2.1.trans e,eq.2.2.trans t⟩,?_,?_⟩
  · intro j
    have cover:=Finset.sum_le_sum (s:=B) (fun (v : V) _ => (show j.val≤degree A v+(j.val-degree A v) by omega))
    rw [Finset.sum_const,smul_eq_mul,Nat.mul_comm B.card,Finset.sum_add_distrib] at cover
    have more : (∑y∈B,(j.val-degree A y))≤∑y∈L,(j.val-degree A y):=Finset.sum_le_sum_of_subset bp
    rw [weightedFrequency A L (fun d => j.val-d)] at more
    exact cover.trans (Nat.add_le_add_left more _)
  · have eq:=weightedFrequency A L (fun d => if d%2≠A.card%2 then 1 else 0)
    simp only [←Finset.card_filter] at eq
    change (exceptions A c).card=_ at eq
    rw [←eq]; exact exceptionWeights ap
end Cached8101.Cross
#print axioms Cached8101.Cross.histogramSelection
#print axioms Cached8101.Cross.complementEdges
