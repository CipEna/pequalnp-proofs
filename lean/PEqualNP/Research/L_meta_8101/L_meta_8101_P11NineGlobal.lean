import PEqualNP.Research.L_meta_8101.L_meta_8101_P11NineSquareData
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11CoreGrid
namespace Cached8101.Cross.BlockBudget
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 650000
theorem noFifteenNineSorted (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {S} (tight : Matching.TightSet K (paired f).card S) (c)
    (nine : (paired f).card=9) (a : (core K.A K.B c).card=10) (b : (core K.A K.B (!c)).card=10)
    (order : (pureSigns K f c).card≤(pureSigns K f (!c)).card) (e : edges (core K.A K.B c) (core K.A K.B (!c))=15) : False:=by
  let A:=core K.A K.B c; let B:=core K.A K.B (!c)
  have ap : A⊆sameColor c:=fun _ hm => mem_sameColor.mpr (coreMem.mp hm).1
  have bp : B⊆sameColor (!c):=fun _ hm => mem_sameColor.mpr (coreMem.mp hm).1
  have tab : ∀d : Fin 6,admissibleDegree 10 10 15 d.val=true → d.val≤3:=by decide
  have col (v) (vb : v∈B) : degree A v≤3:=by
    have z:=selectedDegree ap bp vb
    change admissibleDegree (core K.A K.B c).card (core K.A K.B (!c)).card (edges A B) _=true at z
    change edges A B=15 at e; rw [a,b,e] at z
    exact tab ⟨_,Nat.lt_succ_of_le (maxDegree _ _)⟩ z
  have row (v) (va : v∈A) : degree B v≤3:=by
    have z:=selectedDegree bp (by simpa only [Bool.not_not] using ap) va
    change admissibleDegree (core K.A K.B (!c)).card (core K.A K.B c).card (edges B A) _=true at z
    change edges A B=15 at e; rw [b,a,symmetric B A,e] at z
    exact tab ⟨_,Nat.lt_succ_of_le (maxDegree _ _)⟩ z
  have data:=squareNineData (twoOnLargeCore K ho pref tight c a.ge (by omega)) order ((partsCount K ho c).trans nine)
  exact List.not_mem_nil (applyTable K ho pref tight c data nine a b rfl rfl rfl col row e)

theorem manyShared (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {S} (tight : Matching.TightSet K (paired f).card S) (c)
    (many : 9≤(paired f).card) : 16≤edges (core K.A K.B c) (core K.A K.B (!c)) := by
  let A:=core K.A K.B c; let B:=core K.A K.B (!c); let k:=(paired f).card
  have ap : A⊆sameColor c:=fun _ hm => mem_sameColor.mpr (coreMem.mp hm).1
  have bp : B⊆sameColor (!c):=fun _ hm => mem_sameColor.mpr (coreMem.mp hm).1
  have left : k≤A.card:=(taggedCount ho c).symm.le.trans (Finset.card_le_card (taggedInCore ho pref c))
  have right : k≤B.card:=(taggedCount ho (!c)).symm.le.trans (Finset.card_le_card (taggedInCore ho pref (!c)))
  change 9≤k at many
  by_cases eqA : A.card=9
  · exact nineSharedFloor K ho pref tight c (by change k=9; omega) eqA
  by_cases eqB : B.card=9
  · have fit:=nineSharedFloor K ho pref tight (!c) (by change k=9; omega) eqB
    simp only [Bool.not_not] at fit; change 16≤edges B A at fit; rwa [symmetric B A] at fit
  have la : A.card≤21:=(Finset.card_le_card ap).trans ((by decide : ∀d,(sameColor d).card≤21) c)
  have lb : B.card≤21:=(Finset.card_le_card bp).trans ((by decide : ∀d,(sameColor d).card≤21) (!c))
  have geom:=Density.lower ap bp (by omega) (by omega)
  by_cases small : A.card=10 ∧ B.card=10
  · obtain ⟨a,b⟩:=small
    by_cases ten : k=10
    · exact ((newFloors K ho pref tight c).2 10 ten (Or.inr rfl) a b).1
    have nine : k=9:=by omega
    rw [a,b] at geom
    change 15≤edges A B at geom
    by_contra! lf; change edges A B<16 at lf
    have total : edges A B=15:=by omega
    by_cases ord : (pureSigns K f c).card≤(pureSigns K f (!c)).card
    · exact noFifteenNineSorted K ho pref tight c nine a b ord total
    · apply noFifteenNineSorted K ho pref tight (!c) nine b
      · simpa only [Bool.not_not] using a
      · simp only [Bool.not_not]; omega
      · simp only [Bool.not_not]; exact (symmetric B A).trans total
  have grid : ∀ (i j : Fin 12), (0 : Nat) < (i.val+j.val) → 16≤(Density.atSize (10+i.val) (10+j.val)).floor:=by decide +kernel
  have inst:=grid ⟨A.card-10,by omega⟩ ⟨B.card-10,by omega⟩ (by change 0<(A.card-10)+(B.card-10); omega)
  change 16≤(Density.atSize (10+(A.card-10)) (10+(B.card-10))).floor at inst
  rw [show 10+(A.card-10)=A.card by omega,show 10+(B.card-10)=B.card by omega] at inst
  exact inst.trans geom
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.manyShared
