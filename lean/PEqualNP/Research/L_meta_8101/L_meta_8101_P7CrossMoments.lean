import PEqualNP.Research.L_meta_8101.L_meta_8101_DoubleNeighborGeometry
namespace Cached8101.Cross
attribute [local irreducible] near
def degree (A : Finset V) (y : V) := (A.filter fun x => x∈near y).card
def edges (A B : Finset V) := ∑y∈B, degree A y
theorem symmetric (A B : Finset V) : edges A B=edges B A := by
  classical
  have flip (x y : V) : x∈near y ↔ y∈near x := ⟨fun h => near_mem.mpr (near_mem.mp h).symm,fun h => near_mem.mpr (near_mem.mp h).symm⟩
  unfold edges degree
  simp only [Finset.card_filter]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => by
    by_cases h : x∈near y
    · simp only [h,(flip x y).mp h,ite_true]
    · have n : y∉near x := fun t => h ((flip x y).mpr t)
      simp only [h,n,ite_false]))
theorem maxDegree (A : Finset V) (y : V) : degree A y≤5 :=
  (Finset.card_le_card (show A.filter (fun x => x∈near y) ⊆ near y from fun _ h => (Finset.mem_filter.mp h).2)).trans_eq (nearFive _)
theorem total {A : Finset V} {c} (sub : A⊆sameColor c) : edges A (sameColor (!c))=5*A.card := by
  rw [symmetric]
  have five (p) (pm : p∈A) : degree (sameColor (!c)) p=5 := by
    have eq : (sameColor (!c)).filter (fun y => y∈near p)=near p := Finset.ext (fun y => ⟨fun h => (Finset.mem_filter.mp h).2,fun h =>
      Finset.mem_filter.mpr ⟨mem_sameColor.mpr (by rw [←mem_sameColor.mp (sub pm)]; exact boolOpposite (colorsDiffer (near_mem.mp h))),h⟩⟩)
    exact (congrArg Finset.card eq).trans (nearFive _)
  simp only [edges,Finset.sum_congr rfl five,Finset.sum_const,smul_eq_mul,Nat.mul_comm]
theorem pairs (A B : Finset V) : (∑y∈B,(degree A y).choose 2)≤A.card.choose 2 := by
  classical
  let F (y : V) := (A.filter fun p => p∈near y).powersetCard 2
  have apart : (B : Set V).PairwiseDisjoint F := by
    intro y _ z _ ne
    apply Finset.disjoint_left.mpr
    intro R ry rz
    obtain ⟨i,sz⟩ := Finset.mem_powersetCard.mp ry
    obtain ⟨j,_⟩ := Finset.mem_powersetCard.mp rz
    have sub : R⊆near y ∩ near z := fun x xm => Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (i xm)).2,(Finset.mem_filter.mp (j xm)).2⟩
    have h := (Finset.card_le_card sub).trans (commonSmall _ _ ne)
    omega
  have sub : B.biUnion F⊆A.powersetCard 2 := by
    intro R rm
    obtain ⟨y,_,ry⟩ := Finset.mem_biUnion.mp rm
    obtain ⟨rs,sz⟩ := Finset.mem_powersetCard.mp ry
    exact Finset.mem_powersetCard.mpr ⟨rs.trans (Finset.filter_subset _ _),sz⟩
  have upper := Finset.card_le_card sub
  simpa only [Finset.card_biUnion apart,F,Finset.card_powersetCard,degree] using upper

def pairSum (A B : Finset V) := ∑y∈B,(degree A y).choose 2
private theorem slopes : ∀ n : Fin 6, 2*n.val≤n.val.choose 2+3 ∧
    3*n.val≤n.val.choose 2+6 ∧ n.val≤n.val.choose 2+1 := by decide
theorem tangents (A B : Finset V) :
    2*edges A B≤pairSum A B+3*B.card ∧
    3*edges A B≤pairSum A B+6*B.card ∧ edges A B≤pairSum A B+B.card := by
  have s (y) := slopes ⟨degree A y,by have := maxDegree A y; omega⟩
  have h2 := Finset.sum_le_sum (s:=B) (fun y _ => (s y).1)
  have h3 := Finset.sum_le_sum (s:=B) (fun y _ => (s y).2.1)
  have h1 := Finset.sum_le_sum (s:=B) (fun y _ => (s y).2.2)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum, Finset.sum_const, smul_eq_mul, Nat.mul_one] at h2 h3 h1
  change 2*(∑y∈B,degree A y)≤_ ∧ 3*(∑y∈B,degree A y)≤_ ∧ (∑y∈B,degree A y)≤_
  exact ⟨by simpa only [pairSum,Nat.mul_comm B.card] using h2,by simpa only [pairSum,Nat.mul_comm B.card] using h3,h1⟩
theorem lowerBounds {A B : Finset V} {c} (ap : A⊆sameColor c) (bp : B⊆sameColor (!c)) :
    10*A.card≤2*edges A B+A.card.choose 2+3*(21-B.card) ∧
    15*A.card≤2*edges A B+A.card.choose 2+6*(21-B.card)+B.card := by
  let R := sameColor (!c) \ B
  have rs := Finset.card_sdiff_add_card_eq_card bp
  have shore : (sameColor (!c)).card=21 := (by decide : ∀d,(sameColor d).card=21) _
  have es : edges A R+edges A B=edges A (sameColor (!c)) := Finset.sum_sdiff bp
  have ps : pairSum A R+pairSum A B=pairSum A (sameColor (!c)) := Finset.sum_sdiff bp
  have cap : pairSum A (sameColor (!c))≤A.card.choose 2 := pairs _ _
  have t := total ap
  have h := tangents A R
  have h' := (tangents A B).2.2
  change R.card+B.card=(sameColor (!c)).card at rs
  omega
theorem fourBounds {A B : Finset V} {c} (ap : A⊆sameColor c) (bp : B⊆sameColor (!c)) :
    (A.card=8 → B.card=10 → 10≤edges A B) ∧ (A.card=9 → B.card=9 → 9≤edges A B) ∧
    (A.card=9 → B.card=10 → 12≤edges A B) ∧ (A.card=10 → B.card=10 → 15≤edges A B) := by
  have h := lowerBounds ap bp
  refine ⟨?_,?_,?_,?_⟩ <;> intro a b <;> rw [a,b] at h <;> norm_num [Nat.choose] at h <;> omega
end Cached8101.Cross
#print axioms Cached8101.Cross.fourBounds
