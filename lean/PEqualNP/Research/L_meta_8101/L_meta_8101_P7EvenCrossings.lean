import PEqualNP.Research.L_meta_8101.L_meta_8101_P7OddPlane
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7Histograms
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 550000
def evenCount (A B : Finset V) := (B.filter fun y => Even (degree A y)).card

theorem evenBuckets (A B : Finset V) :
    evenCount A B=frequency A B 0+frequency A B 2+frequency A B 4 := by
  classical
  have eq := weightedFrequency A B (fun d => if Even d then 1 else 0)
  rw [←Finset.card_filter] at eq
  change evenCount A B=_ at eq
  norm_num [Finset.sum_range_succ] at eq
  simp only [show ¬Even (3:Nat) by decide,show Even (4:Nat) by decide,show ¬Even (5:Nat) by decide,ite_true,ite_false] at eq
  omega

theorem evenPartition {A B : Finset V} {c} (bp : B⊆sameColor (!c)) :
    evenCount A (sameColor (!c) \ B)+evenCount A B=(evenLines A c).card := by
  classical
  simpa only [evenCount,evenLines,Finset.card_filter] using (Finset.sum_sdiff (f:=fun y => if Even (degree A y) then (1:Nat) else 0) bp)

theorem freqForbidden {A B : Finset V} {c i} (ap : A⊆sameColor c) (bp : B⊆sameColor (!c))
    (no : admissibleDegree A.card B.card (edges A B) i=false) : frequency A B i=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro y ym eq
  have t := selectedDegree ap bp ym
  rw [eq,no] at t; contradiction
theorem exteriorForbidden {A B : Finset V} {c i} (ap : A⊆sameColor c) (bp : B⊆sameColor (!c))
    (no : admissibleDegree A.card (21-B.card) (5*A.card-edges A B) i=false) :
    frequency A (sameColor (!c) \ B) i=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro y ym eq
  have t := exteriorDegree ap bp ym
  rw [eq,no] at t; contradiction

theorem noTenInPlane {A B : Finset V} {c} (ap : A⊆sameColor c) (bp : B⊆sameColor (!c))
    (a : A.card=9) (b : B.card=9) : edges A B≠10 := by
  intro e
  let R:=sameColor (!c) \ B
  have part := evenPartition (A:=A) bp
  rw [evenBuckets,evenBuckets] at part
  have z := freqForbidden (i:=4) ap bp (by rw [a,b,e]; decide)
  have t := exteriorForbidden (i:=0) ap bp (by rw [a,b,e]; decide)
  have hist := nineTenHistogram ap bp a b e
  have four : (evenLines A c).card=4 := by rcases hist with h|h <;> omega
  rcases evenLineGap ap (by rw [a]; decide) with empty|six
  · rw [empty,Finset.card_empty] at four; contradiction
  · omega

/-- At twelve crossings from nine points to ten lines, those nine points
meet every line in one or three. Exactly one of the ten selected lines
meets three. -/
theorem twelvePencils {A B : Finset V} {c} (ap : A⊆sameColor c) (bp : B⊆sameColor (!c))
    (a : A.card=9) (b : B.card=10) (e : edges A B=12) :
    (∀y∈sameColor (!c),degree A y=1 ∨ degree A y=3) ∧ frequency A B 3=1 := by
  let R:=sameColor (!c) \ B
  have re : edges A R+edges A B=5*A.card := (Finset.sum_sdiff bp).trans (total ap)
  have rp : pairSum A R+pairSum A B=A.card.choose 2 := (Finset.sum_sdiff bp).trans (totalPairs ap)
  have rs : R.card+B.card=21 := (Finset.card_sdiff_add_card_eq_card bp).trans ((by decide : ∀d,(sameColor d).card=21) _)
  have h := histEquations A B; have g := histEquations A R
  dsimp only at h g
  have z (i) (no : admissibleDegree 9 10 12 i=false) : frequency A B i=0 :=
    freqForbidden ap bp (by rw [a,b,e]; exact no)
  have t (i) (no : admissibleDegree 9 11 33 i=false) : frequency A R i=0 :=
    exteriorForbidden ap bp (by rw [a,b,e]; exact no)
  have z4 := z 4 (by decide); have z5 := z 5 (by decide)
  have t0 := t 0 (by decide); have t1 := t 1 (by decide); have t5 := t 5 (by decide)
  have part := evenPartition (A:=A) bp
  change evenCount A R+_= _ at part
  rw [evenBuckets,evenBuckets] at part
  rw [a] at rp; change _+_=36 at rp
  have gap := evenLineGap ap (by rw [a]; decide)
  have empty : evenLines A c=∅ := by rcases gap with z|lim; exact z; omega
  have count : (evenLines A c).card=0 := by rw [empty,Finset.card_empty]
  have one : frequency A B 3=1 := by omega
  refine ⟨fun y ym => ?_,one⟩
  have no : ¬Even (degree A y) := fun ev => by
    have impossible : y∈evenLines A c := Finset.mem_filter.mpr ⟨ym,ev⟩
    rw [empty] at impossible; exact Finset.notMem_empty _ impossible
  have max := maxDegree A y
  have five : degree A y≠5 := by
    intro eq
    by_cases yb : y∈B
    · have nz := Finset.card_pos.mpr (show (B.filter fun x => degree A x=5).Nonempty from ⟨y,Finset.mem_filter.mpr ⟨yb,eq⟩⟩)
      change 0<frequency A B 5 at nz; omega
    · have yr : y∈R := Finset.mem_sdiff.mpr ⟨ym,yb⟩
      have nz := Finset.card_pos.mpr (show (R.filter fun x => degree A x=5).Nonempty from ⟨y,Finset.mem_filter.mpr ⟨yr,eq⟩⟩)
      change 0<frequency A R 5 at nz; omega
  have vals : ∀t : Fin 6,¬Even t.val → t.val≠5 → t.val=1 ∨ t.val=3 := by decide
  exact vals ⟨_,Nat.lt_succ_of_le max⟩ no five
end Cached8101.Cross
#print axioms Cached8101.Cross.noTenInPlane
#print axioms Cached8101.Cross.twelvePencils

