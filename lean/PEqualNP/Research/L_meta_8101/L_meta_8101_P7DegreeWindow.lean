import PEqualNP.Research.L_meta_8101.L_meta_8101_P7PlaneMoments
namespace Cached8101.Cross
attribute [local irreducible] near

/-- Removing one actual selected line before applying the two tangent bounds
retains the cost of that line's exact degree. -/
def admissibleDegree (a b e d : Nat) : Bool :=
  decide (d≤e ∧ ∀i j : Fin 6,
    i.val*(e-d)+j.val*(5*a-e)+d.choose 2 ≤
      a.choose 2+(b-1)*(i.val+1).choose 2+(21-b)*(j.val+1).choose 2)

theorem selectedDegree {A B : Finset V} {c y} (ap : A⊆sameColor c)
    (bp : B⊆sameColor (!c)) (ym : y∈B) :
    admissibleDegree A.card B.card (edges A B) (degree A y)=true := by
  classical
  let R := sameColor (!c) \ B
  have re : edges A R+edges A B=5*A.card := (Finset.sum_sdiff bp).trans (total ap)
  have rp : pairSum A R+pairSum A B=A.card.choose 2 := (Finset.sum_sdiff bp).trans (totalPairs ap)
  have rs : R.card+B.card=21 := (Finset.card_sdiff_add_card_eq_card bp).trans ((by decide : ∀d,(sameColor d).card=21) _)
  have se : edges A (B.erase y)+degree A y=edges A B := Finset.sum_erase_add _ _ ym
  have sp : pairSum A (B.erase y)+(degree A y).choose 2=pairSum A B := Finset.sum_erase_add _ _ ym
  have ss := Finset.card_erase_add_one ym
  apply decide_eq_true
  refine ⟨by omega,fun i j => ?_⟩
  rw [show edges A B-degree A y=edges A (B.erase y) by omega,
    show 5*A.card-edges A B=edges A R by omega,
    show B.card-1=(B.erase y).card by omega,show 21-B.card=R.card by omega]
  have l := tangent A (B.erase y) i
  have r := tangent A R j
  omega

theorem exteriorDegree {A B : Finset V} {c y} (ap : A⊆sameColor c)
    (bp : B⊆sameColor (!c)) (ym : y∈sameColor (!c) \ B) :
    admissibleDegree A.card (21-B.card) (5*A.card-edges A B) (degree A y)=true := by
  let R := sameColor (!c) \ B
  have re : edges A R+edges A B=5*A.card := (Finset.sum_sdiff bp).trans (total ap)
  have rs : R.card+B.card=21 := (Finset.card_sdiff_add_card_eq_card bp).trans ((by decide : ∀d,(sameColor d).card=21) _)
  rw [show 21-B.card=R.card by omega,show 5*A.card-edges A B=edges A R by omega]
  exact selectedDegree ap Finset.sdiff_subset ym

/-- Exact local degree restrictions at the 12-incidence (10,9) boundary. -/
theorem tenAgainstNine {A B : Finset V} {c} (ap : A⊆sameColor c) (bp : B⊆sameColor (!c))
    (a : A.card=10) (b : B.card=9) (e : edges A B=12) :
    (∀y∈B,degree A y=1 ∨ degree A y=2) ∧
    (∀y∈sameColor (!c) \ B,degree A y=3 ∨ degree A y=4) := by
  have ins : ∀d : Fin 6,admissibleDegree 10 9 12 d.val=true → d.val=1 ∨ d.val=2 := by decide
  have out : ∀d : Fin 6,admissibleDegree 10 12 38 d.val=true → d.val=3 ∨ d.val=4 := by decide
  constructor
  · intro y ym
    exact ins ⟨degree A y,Nat.lt_succ_of_le (maxDegree A y)⟩ (by simpa only [a,b,e] using selectedDegree ap bp ym)
  · intro y ym
    exact out ⟨degree A y,Nat.lt_succ_of_le (maxDegree A y)⟩ (by simpa only [a,b,e] using exteriorDegree ap bp ym)
end Cached8101.Cross
#print axioms Cached8101.Cross.tenAgainstNine

