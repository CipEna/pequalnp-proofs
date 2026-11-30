import PEqualNP.Research.L_meta_8101.L_meta_8101_P8TwoCells
namespace Cached8101.Cross.Board
attribute [local irreducible] near
set_option maxHeartbeats 650000
variable {A T B M : Finset V}
theorem profile (D : Board A T B M) (tag : T.card=6) (size : A.card=9)
    (row : ∀q∈A,degree B q≤2) (col : ∀m∈B,degree A m≤2) :
    Profile (edges T M) (edges T (B \ M)) (edges (A \ T) M) (edges (A \ T) (B \ M)) := by
  classical
  let U:=A \ T
  let Z:=B \ M
  let t (j):=twoColorClass T D.lab j
  let u (j):=twoColorClass U D.lab j
  let a (j):=clearOf (t j) Z
  let b (j):=clearOf (u j) Z
  have tt (j) : t j⊆T:=Finset.filter_subset _ _
  have uu (j) : u j⊆U:=Finset.filter_subset _ _
  have ua : U⊆A:=Finset.sdiff_subset
  have cell (j : Fin 2) : Cell (t j) (u j) (a j) (b j) M := by
    refine ⟨D.mate,fun p pm => D.mates p (tt j pm),D.unique.mono (tt j),Finset.sdiff_subset,Finset.sdiff_subset,
      Finset.disjoint_left.mpr (fun _ pt pu => (Finset.mem_sdiff.mp (uu j pu)).2 (tt j pt)),?_⟩
    intro p pt q qm ne
    obtain ⟨pm,lp⟩:=Finset.mem_filter.mp pt
    rcases Finset.mem_union.mp qm with at'|bt
    · obtain ⟨qt,nq⟩:=Finset.mem_sdiff.mp at'
      exact D.out p pm q (D.tagA (tt j qt)) (fun y yu qy => nq (Finset.mem_biUnion.mpr ⟨y,yu,qy⟩))
        (lp.trans (Finset.mem_filter.mp qt).2.symm) ne
    · obtain ⟨qu,nq⟩:=Finset.mem_sdiff.mp bt
      exact D.out p pm q (ua (uu j qu)) (fun y yu qy => nq (Finset.mem_biUnion.mpr ⟨y,yu,qy⟩))
        (lp.trans (Finset.mem_filter.mp qu).2.symm) ne
  let C:=cell
  have low (j : Fin 2):= (C j).cost
  have lim (j : Fin 2):=(C j).limits A ((tt j).trans D.tagA) ((uu j).trans ua)
    (fun p pm => (Packing.degreeMono D.tagB p).trans (row p pm)) (fun m mm => col m (D.tagB mm))
  have tpart : (t 0).card+(t 1).card=T.card:=(Finset.card_union_of_disjoint (splitClass T D.lab).2).symm.trans (congrArg Finset.card (splitClass T D.lab).1)
  have upart : (u 0).card+(u 1).card=U.card:=(Finset.card_union_of_disjoint (splitClass U D.lab).2).symm.trans (congrArg Finset.card (splitClass U D.lab).1)
  have uc : U.card=3:=by have s:=Finset.card_sdiff_add_card_eq_card D.tagA; change U.card+T.card=A.card at s; omega
  have t0 := Finset.card_le_card (C 0).clearT
  have t1 := Finset.card_le_card (C 1).clearT
  have u0 := Finset.card_le_card (C 0).clearU
  have u1 := Finset.card_le_card (C 1).clearU
  have x0 := missedCost (t 0) Z; have x1:=missedCost (t 1) Z
  have w0 := missedCost (u 0) Z; have w1:=missedCost (u 1) Z
  change _≤(a 0).card+_ at x0; change _≤(a 1).card+_ at x1
  change _≤(b 0).card+_ at w0; change _≤(b 1).card+_ at w1
  have zsum : edges (t 0) M+edges (t 1) M=edges T M:=splitEdges _ _ _
  have xsum : edges (t 0) Z+edges (t 1) Z=edges T Z:=splitEdges _ _ _
  have ysum : edges (u 0) M+edges (u 1) M=edges U M:=splitEdges _ _ _
  have wsum : edges (u 0) Z+edges (u 1) Z=edges U Z:=splitEdges _ _ _
  refine ⟨(t 0).card,(t 1).card,(a 0).card,(a 1).card,(b 0).card,(b 1).card,tpart.trans tag,
    t0,t1,by omega,(Nat.add_le_add (low 0).1 (low 1).1).trans zsum.le,
    (Nat.add_le_add (low 0).2 (low 1).2).trans ysum.le,?_,?_,(lim 0).1,(lim 0).2.1,(lim 0).2.2.1,(lim 0).2.2.2,lim 1⟩
  · change 6≤(a 0).card+(a 1).card+edges T Z
    omega
  · change 3≤(b 0).card+(b 1).card+edges U Z
    omega
end Cached8101.Cross.Board
#print axioms Cached8101.Cross.Board.profile
