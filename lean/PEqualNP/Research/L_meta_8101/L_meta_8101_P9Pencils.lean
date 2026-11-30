import PEqualNP.Research.L_meta_8101.L_meta_8101_P7PlaneMoments
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 650000
def pencilLeft (p q : V) := near p \ near q
def pencilGrid (p q : V) := pencilLeft p q ×ˢ pencilLeft q p
def region (z : V×V) := near z.1 ∪ near z.2
def fitsPencils (p q : V) (W : Finset V) := (pencilGrid p q).filter (fun z => W⊆region z)

theorem leftFour {p q : V} (ne : p≠q) (col : color p=color q) : (pencilLeft p q).card=4 := by
  have sz:=Finset.card_sdiff_add_card_inter (near p) (near q)
  have m:=Finset.card_pos.mpr (planeMeet p q ne col)
  have u:=commonSmall p q ne
  rw [nearFive] at sz; unfold pencilLeft; omega
theorem gridSize {p q : V} (ne : p≠q) (col : color p=color q) : (pencilGrid p q).card=16 := by
  rw [pencilGrid,Finset.card_product,leftFour ne col,leftFour ne.symm col.symm]

theorem transNear {p l : V} (h : l∈near p) : p∈near l:=near_mem.mpr (near_mem.mp h).symm
theorem endsIn {p q : V} {z} (zg : z∈pencilGrid p q) : p∈near z.1 ∧ q∈near z.2 :=
  ⟨transNear (Finset.mem_sdiff.mp (Finset.mem_product.mp zg).1).1,
   transNear (Finset.mem_sdiff.mp (Finset.mem_product.mp zg).2).1⟩

theorem gridDifferent {p q : V} {z w} (zg : z∈pencilGrid p q) (wg : w∈pencilGrid p q) : z.1≠w.2 :=
  fun eq => (Finset.mem_sdiff.mp (Finset.mem_product.mp zg).1).2 (eq ▸ (Finset.mem_sdiff.mp (Finset.mem_product.mp wg).2).1)

theorem unionNine {p q : V} {z} (zg : z∈pencilGrid p q) (col : color p=color q) : (region z).card=9 := by
  have g:=Finset.mem_product.mp zg
  have cl : color z.1=color z.2:= (boolOpposite (colorsDiffer (near_mem.mp (Finset.mem_sdiff.mp g.1).1))).trans
    ((congrArg Bool.not col).trans (boolOpposite (colorsDiffer (near_mem.mp (Finset.mem_sdiff.mp g.2).1))).symm)
  have ne:=gridDifferent zg zg
  have positive:=Finset.card_pos.mpr (planeMeet _ _ ne cl)
  have upper:=commonSmall _ _ ne
  have sz:=Finset.card_union_add_card_inter (near z.1) (near z.2)
  rw [nearFive,nearFive] at sz; unfold region; omega

theorem crossIntersection {p q : V} {z w} (zg : z∈pencilGrid p q) (wg : w∈pencilGrid p q)
    (x : z.1≠w.1) (y : z.2≠w.2) : (region z∩region w).card≤4 := by
  let A:=near z.1 ∩ near w.1
  let B:=near z.1 ∩ near w.2
  let C:=near z.2 ∩ near w.1
  let D:=near z.2 ∩ near w.2
  have sub : region z ∩ region w⊆(A∪B)∪(C∪D) := by
    intro v vm; obtain ⟨i,j⟩:=Finset.mem_inter.mp vm
    rcases Finset.mem_union.mp i with a|b <;> rcases Finset.mem_union.mp j with c|d
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨a,c⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨a,d⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨b,c⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨b,d⟩))
  have a : A.card≤1:=commonSmall _ _ x
  have b : B.card≤1:=commonSmall _ _ (gridDifferent zg wg)
  have c : C.card≤1:=commonSmall _ _ (gridDifferent wg zg).symm
  have d : D.card≤1:=commonSmall _ _ y
  have le:= (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have l:=Finset.card_union_le A B; have r:=Finset.card_union_le C D; omega

theorem sameIntersection (u v w : V) (diff : v≠w) : ((near u∪near v) ∩ (near u∪near w)).card≤6 := by
  have sub : (near u∪near v) ∩ (near u∪near w)⊆near u∪(near v∩near w) := by
    intro x xm
    simp only [Finset.mem_inter,Finset.mem_union] at xm ⊢
    tauto
  have h:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have n:=nearFive u; have t:=commonSmall v w diff; omega

theorem gridIntersection {p q : V} {z w} (zg : z∈pencilGrid p q) (wg : w∈pencilGrid p q)
    (ne : z≠w) : (region z∩region w).card≤6 := by
  by_cases x : z.1=w.1
  · have y : z.2≠w.2:=fun h => ne (Prod.ext x h)
    simpa only [region,x] using sameIntersection w.1 z.2 w.2 y
  · by_cases y : z.2=w.2
    · have h:=sameIntersection w.2 z.1 w.1 x
      simpa only [region,y,Finset.union_comm (near z.1),Finset.union_comm (near w.1)] using h
    · exact (crossIntersection zg wg x y).trans (by decide)

theorem sevenFits {p q : V} {W : Finset V} (wide : 7≤W.card) : (fitsPencils p q W).card≤1 := by
  apply Finset.card_le_one.mpr
  intro z zm w wm
  obtain ⟨zg,sub⟩:=Finset.mem_filter.mp zm
  obtain ⟨wg,sub'⟩:=Finset.mem_filter.mp wm
  by_contra ne
  have t:=Finset.card_le_card (Finset.subset_inter sub sub')
  have h:=gridIntersection zg wg ne; omega
end Cached8101.Cross
#print axioms Cached8101.Cross.sevenFits
