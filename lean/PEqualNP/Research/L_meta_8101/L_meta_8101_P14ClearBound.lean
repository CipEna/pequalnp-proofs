import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Cell
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 1100000
theorem AnchorCell.totalBound {S C B:Finset V} (F:AnchorCell S C B) (n:2≤S.card):
    C.card≤S.card+1:=by
  have split:=Finset.card_sdiff_add_card_inter C S
  have m:=Finset.card_le_card (Finset.inter_subset_right : C∩S⊆S)
  have small:=F.outer n
  omega

/-- With seven tagged vertices, two physical pure signs can serve at most
three core vertices remaining clear of the opposite blockers. -/
theorem clearBoundOrdered {c:Bool} {A B L H X Y:Finset V}
    (F:AnchorCell L X B) (G:AnchorCell H Y B)
    (ap:A⊆sameColor c) (bp:B⊆sameColor (!c)) (aa:A.card=10) (bb:B.card=10) (e:edges A B=15)
    (la:L⊆A) (ya:Y⊆A) (apart:Disjoint L H) (row:∀q∈A,degree B q≤3)
    (ord:L.card≤H.card) (sz:L.card+H.card=7) (off:(X\L).card≤2):X.card+Y.card≤3:=by
  have hg:H.card≥4:=by omega
  have low:=G.heavy hg
  by_cases zero:Y.card=0
  · rw [zero,Nat.add_zero]
    by_cases nl:3≤L.card
    · by_contra! many
      have le:=Finset.card_le_card (F.inside nl (by omega))
      omega
    · by_cases two:2≤L.card
      · have le:=F.totalBound two;omega
      · have split:=Finset.card_sdiff_add_card_inter X L
        have le:=Finset.card_le_card (Finset.inter_subset_right : X∩L⊆L)
        omega
  · obtain ⟨y,ym⟩:=Finset.card_pos.mp (Nat.pos_of_ne_zero zero)
    have deg:=G.row ym
    have cap:=row y (ya ym)
    have hmem:y∈H:=by
      by_contra no
      rw [Finset.erase_eq_of_notMem no] at deg
      omega
    have erase:=Finset.card_erase_add_one hmem
    have lh:L.card=3:=by omega
    by_contra! many
    obtain ⟨p,ps,dp⟩:=F.spill lh (by omega) ap bp la aa bb e
    have eq:=richUnique ap bp aa bb e (la ps) (ya ym) dp (by omega)
    exact Finset.disjoint_left.mp apart ps (eq ▸ hmem)

theorem clearBoundPair {c:Bool} {A B L H X Y:Finset V}
    (F:AnchorCell L X B) (G:AnchorCell H Y B)
    (ap:A⊆sameColor c) (bp:B⊆sameColor (!c)) (aa:A.card=10) (bb:B.card=10) (e:edges A B=15)
    (la:L⊆A) (ha:H⊆A) (xa:X⊆A) (ya:Y⊆A) (apart:Disjoint L H)
    (row:∀q∈A,degree B q≤3) (sz:L.card+H.card=7) (off:(X\L).card≤2) (off':(Y\H).card≤2):X.card+Y.card≤3:=by
  rcases le_total L.card H.card with ord|ord
  · exact clearBoundOrdered F G ap bp aa bb e la ya apart row ord sz off
  · have h:=clearBoundOrdered G F ap bp aa bb e ha xa apart.symm row ord (by omega) off'
    omega
end Cached8101.Cross
#print axioms Cached8101.Cross.clearBoundPair
