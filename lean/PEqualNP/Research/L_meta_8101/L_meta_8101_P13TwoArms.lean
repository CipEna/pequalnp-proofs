import PEqualNP.Research.L_meta_8101.L_meta_8101_P13FringeCounts
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 1600000
namespace FringeView
variable {T M U Y} (F:FringeView T M U Y)
def TwoArms:Prop:=F.D.n F.low=2 ∧ F.D.a F.low=2 ∧ F.D.a F.high=0
theorem allLow (f:F.TwoArms):F.D.C=F.D.group F.low:=by
  have g:=F.D.sub F.low
  have h:=Finset.eq_of_subset_of_card_le g (f.1.trans f.2.1.symm).le
  have sz:=F.profileCount.2
  rw [←F.clear,f.2.1,f.2.2] at sz
  have eq:=Finset.eq_of_subset_of_card_le (Finset.filter_subset (fun p=>F.D.lab p=F.low) F.D.C) (show F.D.C.card≤F.D.a F.low by rw [f.2.1];omega)
  exact eq.symm.trans h
theorem wireEnds (f:F.TwoArms) {p l} (h:(p,l)∈F.D.wires):p∈F.D.C ∧ l∈F.targets:=by
  obtain ⟨pc,q,qt,ql,_,rfl⟩:=F.D.hasWire.mp h
  have pp:=(Finset.mem_filter.mp ((F.allLow f).le pc)).2
  exact ⟨pc,Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨qt,ql.trans pp⟩,rfl⟩⟩
theorem spent (f:F.TwoArms):F.D.wires.card=2:=by
  rw [F.forcedCount,f.1,f.2.1,f.2.2];simp [Assigned.mass]
theorem targetDirty (pos:(clearOf U Y).Nonempty) {l} (lm:l∈F.targets):l∉clearOf M U:=by
  obtain ⟨p,pg,rfl⟩:=Finset.mem_image.mp lm
  exact F.dirtyMate pos p (Finset.mem_filter.mp pg).1 (Finset.mem_filter.mp pg).2
theorem exhaustWires (G:FringeView M T Y U) (f:F.TwoArms) (g:G.TwoArms)
    (u:(clearOf U Y).Nonempty) (z:edges T M=4) {p l} (pt:p∈T) (lm:l∈M) (inc:p∈near l):
    (p,l)∈F.D.wires ∨ (l,p)∈G.D.wires:=by
  classical
  let W:=G.D.wires.image Prod.swap
  have wc:W.card=G.D.wires.card:=Finset.card_image_of_injective _ (fun _ _ h=>congrArg Prod.swap h)
  have swap {v w:V}: (v,w)∈W ↔ (w,v)∈G.D.wires:=by
    constructor
    · intro h;obtain ⟨⟨q,l⟩,qm,eq⟩:=Finset.mem_image.mp h
      change (l,q)=(v,w) at eq;cases eq;exact qm
    · exact fun m=>Finset.mem_image.mpr ⟨_,m,rfl⟩
  have dis:Disjoint F.D.wires W:=by
    apply Finset.disjoint_left.mpr
    rintro ⟨p,l⟩ m n
    have hit:=(G.wireEnds g (swap.mp n)).1
    exact F.targetDirty u (F.wireEnds f m).2 (G.clear.le hit)
  have sub:F.D.wires∪W⊆incidenceSet T M:=by
    rintro ⟨p,l⟩ m
    rcases Finset.mem_union.mp m with m|m
    · exact F.D.wireEdge m
    · obtain ⟨lm,pt,h⟩:=memInc.mp (G.D.wireEdge (swap.mp m));exact memInc.mpr ⟨pt,lm,near_mem.mpr (near_mem.mp h).symm⟩
  have eq:=Finset.eq_of_subset_of_card_le sub (by rw [incidenceCount,z,Finset.card_union_of_disjoint dis,wc,F.spent f,G.spent g])
  exact (Finset.mem_union.mp (eq.ge (memInc.mpr ⟨pt,lm,inc⟩))).imp_right swap.mp
theorem cleanEdge (G:FringeView M T Y U) (f:F.TwoArms) (g:G.TwoArms)
    (u:(clearOf U Y).Nonempty) (y:(clearOf Y U).Nonempty) (z:edges T M=4)
    {p l} (pc:p∈F.D.C) (lm:l∈M) (inc:p∈near l):
    ∃q∈F.D.C,q≠p ∧ F.D.mate q=l:=by
  rcases F.exhaustWires G f g u z (F.D.clean pc) lm inc with h|h
  · obtain ⟨_,q,qt,ql,ne,eq⟩:=F.D.hasWire.mp h
    have pl:=(Finset.mem_filter.mp ((F.allLow f).le pc)).2
    exact ⟨q,(F.allLow f).ge (Finset.mem_filter.mpr ⟨qt,ql.trans pl⟩),ne,eq⟩
  · exact False.elim (G.targetDirty y (G.wireEnds g h).2 (F.clear.le pc))
theorem dirtyEdge (G:FringeView M T Y U) (f:F.TwoArms) (g:G.TwoArms)
    (u:(clearOf U Y).Nonempty) (z:edges T M=4) {p l} (pt:p∈T) (lm:l∈M) (dirty:l∉G.D.C) (inc:p∈near l):l∈F.targets:=by
  rcases F.exhaustWires G f g u z pt lm inc with h|h
  · exact (F.wireEnds f h).2
  · exact False.elim (dirty (G.wireEnds g h).1)
end FringeView
theorem oneDirtyDegree {M U:Finset V} (sat:edges U M+(clearOf M U).card=M.card) {l} (lm:l∈M) (dirty:l∉clearOf M U):degree U l=1:=by
  classical
  let N:=M\clearOf M U
  have ns:N⊆M:=Finset.sdiff_subset
  have nz (w) (wm:w∈N):1≤degree U w:=by
    have h:=Finset.mem_sdiff.mp wm
    have ev:w∈U.biUnion near:=by by_contra no;exact h.2 (Finset.mem_sdiff.mpr ⟨h.1,no⟩)
    obtain ⟨q,qm,inc⟩:=Finset.mem_biUnion.mp ev
    exact Finset.card_pos.mpr ⟨q,Finset.mem_filter.mpr ⟨qm,near_mem.mpr (near_mem.mp inc).symm⟩⟩
  have ln:l∈N:=Finset.mem_sdiff.mpr ⟨lm,dirty⟩
  have n:=Finset.card_sdiff_add_card_eq_card (show clearOf M U⊆M from Finset.sdiff_subset)
  have rem:=Finset.card_erase_add_one ln
  have sm:=Finset.sum_le_sum (s:=N.erase l) (fun q qm=>nz q (Finset.mem_erase.mp qm).2)
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_one] at sm
  have total:=Finset.sum_erase_add N (degree U) ln
  change _+degree U l=edges U N at total
  change N.card+(clearOf M U).card=M.card at n
  have limit:=edgesMono (Finset.Subset.refl U) ns
  have positive:=nz l ln
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.FringeView.cleanEdge

