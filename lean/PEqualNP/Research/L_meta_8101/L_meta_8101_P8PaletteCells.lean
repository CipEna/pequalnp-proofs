import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Palette
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 650000
def fiber {n} (A : Finset V) (lab : V→Fin n) (j : Fin n) := A.filter fun x => lab x=j
theorem fiberCard {n} (A : Finset V) (lab : V→Fin n) :
    ∑j,(fiber A lab j).card=A.card :=
  (Finset.card_eq_sum_card_fiberwise (s:=A) (t:=Finset.univ) (f:=lab) (fun _ _ => Finset.mem_univ _)).symm
theorem fiberEdges {n} (A B : Finset V) (lab : V→Fin n) : ∑j,edges (fiber A lab j) B=edges A B := by
  simp_rw [symmetric (fiber A lab _) B]
  rw [symmetric A B]
  exact Finset.sum_fiberwise_of_maps_to (s:=A) (t:=Finset.univ) (g:=lab) (fun _ _ => Finset.mem_univ _) (degree B)
namespace Palette
variable {n} {A T B M : Finset V}
variable (D : Palette n A T B M)
abbrev t (j) := fiber T D.lab j
abbrev u (j) := fiber (A \ T) D.lab j
abbrev a (j) := fiber (clearOf T (B \ M)) D.lab j
abbrev b (j) := fiber (clearOf (A \ T) (B \ M)) D.lab j
theorem aSub (j) : D.a j⊆D.t j:=fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1,(Finset.mem_filter.mp h).2⟩
theorem bSub (j) : D.b j⊆D.u j:=fun _ h => Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1,(Finset.mem_filter.mp h).2⟩
def block (j) : Cell (D.t j) (D.u j) (D.a j) (D.b j) M := by
  refine ⟨D.mate,fun p pm => D.mates p (Finset.mem_filter.mp pm).1,D.unique.mono (Finset.filter_subset _ _),D.aSub j,D.bSub j,
    Finset.disjoint_left.mpr (fun _ pt pu => (Finset.mem_sdiff.mp (Finset.mem_filter.mp pu).1).2 (Finset.mem_filter.mp pt).1),?_⟩
  intro p pt q qm ne
  obtain ⟨pm,lp⟩:=Finset.mem_filter.mp pt
  rcases Finset.mem_union.mp qm with at'|bt
  · obtain ⟨qr,lq⟩:=Finset.mem_filter.mp at'
    obtain ⟨qt,clear⟩:=Finset.mem_sdiff.mp qr
    exact D.out p pm q (D.tagA qt) (fun y yu qy => clear (Finset.mem_biUnion.mpr ⟨y,yu,qy⟩)) (lp.trans lq.symm) ne
  · obtain ⟨qr,lq⟩:=Finset.mem_filter.mp bt
    obtain ⟨qu,clear⟩:=Finset.mem_sdiff.mp qr
    exact D.out p pm q (Finset.mem_sdiff.mp qu).1 (fun y yu qy => clear (Finset.mem_biUnion.mpr ⟨y,yu,qy⟩)) (lp.trans lq.symm) ne
theorem dirtyCharge (j) :
    (if (D.b j).card=0 then 0 else (D.a j).card*((D.t j).card-1))≤edges (D.a j) (M \ clearOf M (A \ T)) := by
  classical
  split
  · exact Nat.zero_le _
  · rename_i nz
    obtain ⟨q,qb⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero nz)
    let C:=D.block j
    have into (p) (pt : p∈D.t j) : D.mate p∈M \ clearOf M (A \ T) := by
      have pu:=Finset.mem_filter.mp (D.bSub j qb)
      have ne : q≠p := fun h => (Finset.mem_sdiff.mp pu.1).2 (h ▸ (Finset.mem_filter.mp pt).1)
      have adj:=C.out p pt q (Finset.mem_union_right _ qb) ne
      have d : D.mate p∈(A \ T).biUnion near:=Finset.mem_biUnion.mpr ⟨q,pu.1,near_mem.mpr (near_mem.mp adj).symm⟩
      exact Finset.mem_sdiff.mpr ⟨D.mates p (Finset.mem_filter.mp pt).1,fun clear => (Finset.mem_sdiff.mp clear).2 d⟩
    let F : Cell (D.t j) (D.u j) (D.a j) (D.b j) (M \ clearOf M (A \ T)) :=
      ⟨D.mate,into,D.unique.mono (Finset.filter_subset _ _),C.clearT,C.clearU,C.apart,C.out⟩
    exact F.tightCost.1
end Palette
end Cached8101.Cross
#print axioms Cached8101.Cross.Palette.dirtyCharge

