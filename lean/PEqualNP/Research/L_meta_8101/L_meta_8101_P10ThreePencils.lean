import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Packing
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 600000
theorem twoAlmostPencils {H : Finset V} {m n : V} (ne : m≠n)
    (a : (H \ near m).card≤2) (b : (H \ near n).card≤2) : H.card≤5 := by
  classical
  let X:=H∩near m; let Y:=H∩near n
  have x:=Finset.card_sdiff_add_card_inter H (near m)
  have y:=Finset.card_sdiff_add_card_inter H (near n)
  have sub : X∪Y⊆H:=Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have lim:=Finset.card_le_card sub
  have both:=Finset.card_union_add_card_inter X Y
  have cut : (X∩Y).card≤1:= (Finset.card_le_card (Finset.inter_subset_inter
    (Finset.inter_subset_right (s₁:=H) (s₂:=near m)) Finset.inter_subset_right)).trans (commonSmall m n ne)
  change _+X.card=_ at x; change _+Y.card=_ at y; omega

theorem threeAlmostPencils {H : Finset V} {m n v : V} (mn : m≠n) (mv : m≠v) (nv : n≠v)
    (a : (H \ near m).card≤2) (b : (H \ near n).card≤2) (d : (H \ near v).card≤2) : H.card≤4 := by
  classical
  let X (i : V):=H∩near i
  have bound (i j) (diff : i≠j) : (X i∩X j).card≤1:= (Finset.card_le_card (Finset.inter_subset_inter
    (Finset.inter_subset_right (s₁:=H) (s₂:=near i)) Finset.inter_subset_right)).trans (commonSmall i j diff)
  have first:=Finset.card_union_add_card_inter (X m) (X n)
  have second:=Finset.card_union_add_card_inter (X m∪X n) (X v)
  have sub : (X m∪X n)∪X v⊆H:=Finset.union_subset (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left) Finset.inter_subset_left
  have lim:=Finset.card_le_card sub
  have xy:=bound m n mn; have xv:=bound m v mv; have yv:=bound n v nv
  have comb : ((X m∪X n)∩X v).card≤2:= by
    rw [Finset.union_inter_distrib_right]
    exact (Finset.card_union_le _ _).trans (by omega)
  have parts (i) : (H \ near i).card+(X i).card=H.card:=Finset.card_sdiff_add_card_inter _ _
  have l:=parts m; have r:=parts n; have t:=parts v; omega
end Cached8101.Cross
#print axioms Cached8101.Cross.threeAlmostPencils
