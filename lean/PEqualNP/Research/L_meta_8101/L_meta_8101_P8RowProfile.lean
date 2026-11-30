import PEqualNP.Research.L_meta_8101.L_meta_8101_P8AllCore
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Packing
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 650000

def clearOf (A Z : Finset V) := A \ Z.biUnion near
theorem missedCost (A Z : Finset V) : A.card≤(clearOf A Z).card+edges A Z := by
  have split:=Finset.card_sdiff_add_card_inter A (Z.biUnion near)
  have sub : A ∩ Z.biUnion near⊆Z.biUnion (fun y => near y ∩ A) := by
    intro q qm
    obtain ⟨qa,qu⟩:=Finset.mem_inter.mp qm
    obtain ⟨y,ym,qy⟩:=Finset.mem_biUnion.mp qu
    exact Finset.mem_biUnion.mpr ⟨y,ym,Finset.mem_inter.mpr ⟨qy,qa⟩⟩
  have lim:=(Finset.card_le_card sub).trans Finset.card_biUnion_le
  simp only [intersections] at lim
  change _≤edges A Z at lim
  change (clearOf A Z).card+_=A.card at split
  omega

/-- One color class in the general core-label assignment. T and U are
the tagged and untagged carriers, X and Y the carriers left clear of
the opposite unpaired pencils. -/
structure Cell (T U X Y M : Finset V) where
  mate : V→V
  image : ∀p∈T,mate p∈M
  unique : Set.InjOn mate ↑T
  clearT : X⊆T
  clearU : Y⊆U
  apart : Disjoint T U
  out : ∀p∈T,∀q∈X∪Y,q≠p → q∈near (mate p)
namespace Cell
variable {T U X Y M : Finset V} (C : Cell T U X Y M)
include C in
theorem atRow {q} (qc : q∈X∪Y) : (T.erase q).card≤degree M q := by
  let F:=T.erase q
  have into : F.image C.mate⊆M.filter (fun m => m∈near q) := by
    intro y ym
    obtain ⟨p,pf,rfl⟩:=Finset.mem_image.mp ym
    obtain ⟨ne,pt⟩:=Finset.mem_erase.mp pf
    exact Finset.mem_filter.mpr ⟨C.image p pt,near_mem.mpr (near_mem.mp (C.out p pt q qc ne.symm)).symm⟩
  have cnt:=Finset.card_le_card into
  simpa only [Finset.card_image_of_injOn (C.unique.mono (Finset.erase_subset _ _)),F,degree] using cnt
include C in
theorem cost : X.card*(T.card-1)≤edges T M ∧ Y.card*T.card≤edges U M := by
  have colA (q) (qm : q∈X) : T.card-1≤degree M q := by
    have low:=C.atRow (Finset.mem_union_left _ qm)
    have sz:=Finset.card_erase_add_one (C.clearT qm); omega
  have colB (q) (qm : q∈Y) : T.card≤degree M q := by
    have low:=C.atRow (Finset.mem_union_right _ qm)
    have nt : q∉T:=fun t => Finset.disjoint_left.mp C.apart t (C.clearU qm)
    simpa only [Finset.erase_eq_of_notMem nt] using low
  have t:=Finset.sum_le_sum colA
  have u:=Finset.sum_le_sum colB
  rw [Finset.sum_const,smul_eq_mul] at t u
  have et : edges M X≤edges M T:=Finset.sum_le_sum_of_subset C.clearT
  have eu : edges M Y≤edges M U:=Finset.sum_le_sum_of_subset C.clearU
  rw [symmetric T M,symmetric U M]
  exact ⟨t.trans et,u.trans eu⟩

include C in
theorem limits (A : Finset V) (ta : T⊆A) (ua : U⊆A)
    (row : ∀q∈A,degree M q≤2) (col : ∀m∈M,degree A m≤2) :
    (0<X.card → T.card≤3) ∧ (0<Y.card → T.card≤2) ∧
    (X.card<T.card → X.card+Y.card≤2) ∧ (0<T.card → X.card+Y.card≤3) := by
  have dis:=Finset.disjoint_left.mpr (fun p (px : p∈X) (py : p∈Y) => Finset.disjoint_left.mp C.apart (C.clearT px) (C.clearU py))
  have nearCol (p) (pt : p∈T) : ((X∪Y).erase p).card≤2 := by
    have sub : (X∪Y).erase p⊆A.filter (fun q => q∈near (C.mate p)) := by
      intro q qm
      obtain ⟨ne,qu⟩:=Finset.mem_erase.mp qm
      exact Finset.mem_filter.mpr ⟨(Finset.mem_union.mp qu).elim (fun h => ta (C.clearT h)) (fun h => ua (C.clearU h)),C.out p pt q qu ne⟩
    exact (Finset.card_le_card sub).trans (col _ (C.image _ pt))
  refine ⟨?_,?_,?_,?_⟩
  · intro nz
    obtain ⟨q,qx⟩:=Finset.card_pos.mp nz
    have low:=(C.atRow (Finset.mem_union_left _ qx)).trans (row q (ta (C.clearT qx)))
    have size:=Finset.card_erase_add_one (C.clearT qx); omega
  · intro nz
    obtain ⟨q,qy⟩:=Finset.card_pos.mp nz
    have low:=(C.atRow (Finset.mem_union_right _ qy)).trans (row q (ua (C.clearU qy)))
    have ne : q∉T:=fun t => Finset.disjoint_left.mp C.apart t (C.clearU qy)
    simpa only [Finset.erase_eq_of_notMem ne] using low
  · intro strict
    have ns : ¬T⊆X:=fun sub => (Nat.not_le_of_lt strict) (Finset.card_le_card sub)
    obtain ⟨p,pt,px⟩:=Finset.not_subset.mp ns
    have py : p∉Y:=fun h => Finset.disjoint_left.mp C.apart pt (C.clearU h)
    have n : p∉X∪Y:=fun h => (Finset.mem_union.mp h).elim px py
    simpa only [Finset.erase_eq_of_notMem n, Finset.card_union_of_disjoint dis] using nearCol p pt
  · intro nz
    obtain ⟨p,pt⟩:=Finset.card_pos.mp nz
    have lim:=nearCol p pt
    by_cases pm : p∈X∪Y
    · have sz:=Finset.card_erase_add_one pm
      rw [Finset.card_union_of_disjoint dis] at sz
      omega
    · rw [Finset.erase_eq_of_notMem pm,Finset.card_union_of_disjoint dis] at lim
      omega
end Cell
end Cached8101.Cross
#print axioms Cached8101.Cross.Cell.cost
#print axioms Cached8101.Cross.Cell.limits
