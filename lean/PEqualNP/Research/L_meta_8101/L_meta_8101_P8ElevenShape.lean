import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Unital
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7PlaneCode
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 1500000
/-- At eleven crossings either all selected lines have degree at most
two, or the whole nine-set is a unital with one selected trisecant. -/
theorem elevenShape {A B : Finset V} {c} (ap : A⊆sameColor c) (bp : B⊆sameColor (!c))
    (a : A.card=9) (b : B.card=9) (e : edges A B=11) :
    (∀y∈B,degree A y≤2) ∨
      ((∀y∈sameColor (!c),degree A y=1 ∨ degree A y=3) ∧ frequency A B 3=1) := by
  classical
  let R:=sameColor (!c) \ B
  have re : edges A R+edges A B=5*A.card := (Finset.sum_sdiff bp).trans (total ap)
  have rp : pairSum A R+pairSum A B=A.card.choose 2 := (Finset.sum_sdiff bp).trans (totalPairs ap)
  have rs : R.card+B.card=21 := (Finset.card_sdiff_add_card_eq_card bp).trans ((by decide : ∀d,(sameColor d).card=21) _)
  have h := histEquations A B; have g := histEquations A R
  dsimp only at h g
  have z (i) (no : admissibleDegree 9 9 11 i=false) : frequency A B i=0 :=
    freqForbidden ap bp (by rw [a,b,e]; exact no)
  have t (i) (no : admissibleDegree 9 12 34 i=false) : frequency A R i=0 :=
    exteriorForbidden ap bp (by rw [a,b,e]; exact no)
  have z4:=z 4 (by decide); have z5:=z 5 (by decide)
  have t0:=t 0 (by decide); have t5:=t 5 (by decide)
  have part:=evenPartition (A:=A) bp
  change evenCount A R+_=_ at part
  rw [evenBuckets,evenBuckets] at part
  have parity:=eightEvenLines ap (by rw [a]; decide)
  rw [a] at rp; change _+_=36 at rp
  have pos {D : Finset V} {y} (ym : y∈D) : 0<frequency A D (degree A y) :=
    Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨ym,rfl⟩⟩
  by_cases no : frequency A B 3=0
  · left
    intro y ym
    have q:=pos ym
    have cap:=maxDegree A y
    by_contra! large
    rcases (show degree A y=3 ∨ degree A y=4 ∨ degree A y=5 by omega) with v|v|v <;> rw [v] at q <;> omega
  · right
    have empty : evenLines A c=∅ := by
      rcases parity.2 with eq|large
      · exact eq
      · exfalso; omega
    have zero : (evenLines A c).card=0 := by rw [empty,Finset.card_empty]
    refine ⟨?_,by omega⟩
    intro y ym
    have ne : ¬Even (degree A y) := fun ev => Finset.notMem_empty y (empty ▸ (show y∈evenLines A c from Finset.mem_filter.mpr ⟨ym,ev⟩))
    have nf : degree A y≠5 := by
      intro eq
      by_cases yb : y∈B
      · have n:=pos yb; rw [eq,z5] at n; omega
      · have yr : y∈R:=Finset.mem_sdiff.mpr ⟨ym,yb⟩
        have n:=pos yr; rw [eq,t5] at n; omega
    exact (by decide : ∀i : Fin 6,¬Even i.val → i.val≠5 → i.val=1 ∨ i.val=3)
      ⟨degree A y,Nat.lt_succ_of_le (maxDegree _ _)⟩ ne nf

end Cached8101.Cross
#print axioms Cached8101.Cross.elevenShape
