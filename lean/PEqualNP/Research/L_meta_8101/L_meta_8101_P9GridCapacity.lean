import PEqualNP.Research.L_meta_8101.L_meta_8101_P9Pencils
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 650000

/-- A grid subset in which every pair shares a row or a column lies in one row or one column. -/
theorem gridRook {p q : V} {F : Finset (V×V)} (fg : F⊆pencilGrid p q)
    (pq : p≠q) (col : color p=color q)
    (rook : ∀z∈F,∀w∈F,z.1=w.1 ∨ z.2=w.2) : F.card≤4 := by
  classical
  by_cases empty : F=∅
  · simp [empty]
  obtain ⟨z,zm⟩:=Finset.nonempty_iff_ne_empty.mpr empty
  by_cases fixed : ∀w∈F,w.1=z.1
  · have into : F⊆({z.1}:Finset V) ×ˢ pencilLeft q p := by
      intro w wm
      exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr (fixed w wm),(Finset.mem_product.mp (fg wm)).2⟩
    simpa only [Finset.card_product,Finset.card_singleton,Nat.one_mul,leftFour pq.symm col.symm] using Finset.card_le_card into
  · push Not at fixed
    obtain ⟨w,wm,diff⟩:=fixed
    have wz:=(rook w wm z zm).resolve_left diff
    have into : F⊆pencilLeft p q ×ˢ ({z.2}:Finset V) := by
      intro u um
      have uz:=rook u um z zm; have uw:=rook u um w wm
      have eq : u.2=z.2 := by
        rcases uz with h|h
        · exact ((uw.resolve_left (fun k => diff (k.symm.trans h))).trans wz)
        · exact h
      exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp (fg um)).1,Finset.mem_singleton.mpr eq⟩
    simpa only [Finset.card_product,Finset.card_singleton,Nat.mul_one,leftFour pq col] using Finset.card_le_card into

theorem fiveFits {p q : V} {W : Finset V} (pq : p≠q) (col : color p=color q) (wide : 5≤W.card) :
    (fitsPencils p q W).card≤4 := by
  apply gridRook (Finset.filter_subset _ _) pq col
  intro z zm w wm
  by_contra! opposite
  have a:=Finset.mem_filter.mp zm; have b:=Finset.mem_filter.mp wm
  have h:=Finset.card_le_card (Finset.subset_inter a.2 b.2)
  have t:=crossIntersection a.1 b.1 opposite.1 opposite.2
  omega

theorem oneGridWitness {p q r : V} (pq : p≠q) (col : color p=color q) (pr : p≠r) (qr : q≠r) :
    ((pencilGrid p q).filter (fun z => r∈region z)).card≤7 := by
  classical
  let A:=pencilLeft p q
  let B:=pencilLeft q p
  let X:=A∩near r
  let Y:=B∩near r
  have a : A.card=4:=leftFour pq col; have b : B.card=4:=leftFour pq.symm col.symm
  have capA : X.card≤1:=(Finset.card_le_card (Finset.inter_subset_inter_right (Finset.sdiff_subset : A⊆near p))).trans (commonSmall _ _ pr)
  have capB : Y.card≤1:=(Finset.card_le_card (Finset.inter_subset_inter_right (Finset.sdiff_subset : B⊆near q))).trans (commonSmall _ _ qr)
  have sub : (pencilGrid p q).filter (fun z => r∈region z)⊆(X ×ˢ B)∪((A \ X) ×ˢ Y) := by
    intro z zm
    obtain ⟨zg,reg⟩:=Finset.mem_filter.mp zm
    obtain ⟨az,bz⟩:=Finset.mem_product.mp zg
    by_cases m : z.1∈X
    · exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨m,bz⟩)
    · have m' : r∉near z.1:=fun h => m (Finset.mem_inter.mpr ⟨az,transNear h⟩)
      have right:=(Finset.mem_union.mp reg).resolve_left m'
      exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨az,m⟩,Finset.mem_inter.mpr ⟨bz,transNear right⟩⟩)
  have t:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_product,Finset.card_product,b] at t
  have split:=Finset.card_sdiff_add_card_eq_card (show X⊆A from Finset.inter_subset_left)
  have n:=Nat.mul_le_mul_left (A \ X).card capB
  rw [Nat.mul_one] at n; omega

theorem threeFits {p q : V} {W : Finset V} (pq : p≠q) (col : color p=color q) (wide : 3≤W.card) :
    (fitsPencils p q W).card≤7 := by
  have no : ¬W⊆{p,q}:=fun h => by have count:=Finset.card_le_card h; rw [Finset.card_pair pq] at count; omega
  obtain ⟨r,rm,other⟩:=Finset.not_subset.mp no
  have pr : p≠r:=fun eq => other (eq ▸ Finset.mem_insert_self ..)
  have qr : q≠r:=fun eq => other (Finset.mem_insert_of_mem (eq ▸ Finset.mem_singleton_self ..))
  have sub : fitsPencils p q W⊆(pencilGrid p q).filter (fun z => r∈region z) := fun _ zm =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp zm).1,(Finset.mem_filter.mp zm).2 rm⟩
  exact (Finset.card_le_card sub).trans (oneGridWitness pq col pr qr)
def pencilCapacity (n : Nat) := if 10≤n then 0 else if 7≤n then 1 else if 5≤n then 4 else if 3≤n then 7 else 16
theorem gridCapacity {p q : V} (pq : p≠q) (col : color p=color q) (W : Finset V) :
    (fitsPencils p q W).card≤pencilCapacity W.card := by
  unfold pencilCapacity
  split
  · rename_i big
    by_contra! pos
    obtain ⟨z,zm⟩:=Finset.card_pos.mp pos
    obtain ⟨zg,sub⟩:=Finset.mem_filter.mp zm
    have high:=Finset.card_le_card sub; rw [unionNine zg col] at high; omega
  · split
    · exact sevenFits ‹_›
    · split
      · exact fiveFits pq col ‹_›
      · split
        · exact threeFits pq col ‹_›
        · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (gridSize pq col).le
end Cached8101.Cross
#print axioms Cached8101.Cross.gridCapacity
