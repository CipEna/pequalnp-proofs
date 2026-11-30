import PEqualNP.Research.L_meta_8101.L_meta_8101_P7DegreeWindow
namespace Cached8101.Cross
attribute [local irreducible] near

def frequency (A B : Finset V) (d : Nat) := (B.filter fun y => degree A y=d).card

theorem weightedFrequency (A B : Finset V) (w : Nat→Nat) :
    ∑y∈B,w (degree A y)=∑i∈Finset.range 6, frequency A B i*w i := by
  classical
  have map : (B : Set V).MapsTo (degree A) ↑(Finset.range 6) :=
    fun y _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (maxDegree A y))
  rw [← Finset.sum_fiberwise_of_maps_to map]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_const_nat (fun y ym => congrArg w (Finset.mem_filter.mp ym).2)

theorem histEquations (A B : Finset V) :
    let h:=frequency A B
    h 0+h 1+h 2+h 3+h 4+h 5=B.card ∧
    h 1+2*h 2+3*h 3+4*h 4+5*h 5=edges A B ∧
    h 2+3*h 3+6*h 4+10*h 5=pairSum A B := by
  have n := weightedFrequency A B (fun _ => 1)
  have e := weightedFrequency A B (fun d => d)
  have p := weightedFrequency A B (fun d => d.choose 2)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,
    Finset.sum_const,smul_eq_mul,Nat.mul_one,Nat.mul_zero,Nat.zero_add,Nat.add_zero] at n e p
  norm_num [Nat.choose] at p
  dsimp only
  change edges A B=_ at e
  change pairSum A B=_ at p
  omega

/-- There are exactly two allowed degree histograms at ten crossings between
nine points and nine lines. This classifies distributions, not point orbits. -/
theorem nineTenHistogram {A B : Finset V} {c} (ap : A⊆sameColor c) (bp : B⊆sameColor (!c))
    (a : A.card=9) (b : B.card=9) (e : edges A B=10) :
    let h:=frequency A B
    let g:=frequency A (sameColor (!c) \ B)
    (h 0=0 ∧ h 1=8 ∧ h 2=1 ∧ g 2=2 ∧ g 3=9 ∧ g 4=1) ∨
    (h 0=1 ∧ h 1=6 ∧ h 2=2 ∧ g 2=1 ∧ g 3=11 ∧ g 4=0) := by
  let R:=sameColor (!c) \ B
  have re : edges A R+edges A B=5*A.card := (Finset.sum_sdiff bp).trans (total ap)
  have rp : pairSum A R+pairSum A B=A.card.choose 2 := (Finset.sum_sdiff bp).trans (totalPairs ap)
  have rs : R.card+B.card=21 := (Finset.card_sdiff_add_card_eq_card bp).trans ((by decide : ∀d,(sameColor d).card=21) _)
  have h := histEquations A B
  have g := histEquations A R
  have gone {D : Finset V} {i} (no : ∀y∈D,degree A y≠i) : frequency A D i=0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr no)
  have z (i : Nat) (im : admissibleDegree 9 9 10 i=false) : frequency A B i=0 := gone (by
    intro y ym eq
    have yes := selectedDegree ap bp ym
    rw [a,b,e,eq,im] at yes
    contradiction)
  have t (i : Nat) (im : admissibleDegree 9 12 35 i=false) : frequency A R i=0 := gone (by
    intro y ym eq
    have yes := exteriorDegree ap bp ym
    rw [a,b,e,eq] at yes
    change admissibleDegree 9 12 35 i=true at yes
    rw [im] at yes
    contradiction)
  dsimp only at h g ⊢
  change _ ∨ _ 
  rw [a] at rp; change _+_=36 at rp
  have z3 := z 3 (by decide); have z4 := z 4 (by decide); have z5 := z 5 (by decide)
  have t0 := t 0 (by decide); have t1 := t 1 (by decide); have t5 := t 5 (by decide)
  change (frequency A B 0=0 ∧ frequency A B 1=8 ∧ frequency A B 2=1 ∧ frequency A R 2=2 ∧ frequency A R 3=9 ∧ frequency A R 4=1) ∨ _
  by_cases one : frequency A B 2=1
  · left; omega
  · right; change _ ∧ _ ∧ _ ∧ frequency A R 2=1 ∧ frequency A R 3=11 ∧ frequency A R 4=0; omega
end Cached8101.Cross
#print axioms Cached8101.Cross.nineTenHistogram

