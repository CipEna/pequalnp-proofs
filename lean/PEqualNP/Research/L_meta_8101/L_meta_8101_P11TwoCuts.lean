import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ClearSets
namespace Cached8101.Cross
attribute [local irreducible] near vertices
set_option maxHeartbeats 600000
/-- Two distinct routes force all common surviving holders, after the two
diagonal exceptions, to lie at one point. Count exceptions actually present. -/
theorem erasePairBound {I H : Finset V}
    (cut : ∀p∈I,∀q∈I,p≠q → ((H.erase p).erase q).card≤1) (two : 2≤I.card) :
    H.card≤1+(2-(I \ H).card) := by
  classical
  by_cases many : 2≤(I \ H).card
  · obtain ⟨p,pi,q,qi,ne⟩:=Finset.one_lt_card.mp many
    obtain ⟨pm,ph⟩:=Finset.mem_sdiff.mp pi; obtain ⟨qm,qh⟩:=Finset.mem_sdiff.mp qi
    have z:=cut p pm q qm ne
    rw [Finset.erase_eq_of_notMem ph,Finset.erase_eq_of_notMem qh] at z
    omega
  by_cases some : (I \ H).Nonempty
  · obtain ⟨p,pi⟩:=some; obtain ⟨pm,ph⟩:=Finset.mem_sdiff.mp pi
    have size:=Finset.card_erase_add_one pm
    obtain ⟨q,qe⟩:=Finset.card_pos.mp (show 0<(I.erase p).card by omega)
    obtain ⟨ne,qm⟩:=Finset.mem_erase.mp qe
    have z:=cut p pm q qm ne.symm; rw [Finset.erase_eq_of_notMem ph,Finset.card_erase_eq_ite] at z
    split at z <;> omega
  · have sz:=Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp some)
    obtain ⟨p,pm,q,qm,ne⟩:=Finset.one_lt_card.mp two
    have z:=cut p pm q qm ne
    rw [Finset.card_erase_eq_ite] at z
    split at z <;> rw [Finset.card_erase_eq_ite] at z <;> split at z <;> omega

namespace FreeRoute
variable {K : Candidate} {f : V→OperandId 20} {c : Bool} {R : ProfileRoute K f c} (F : FreeRoute K f c R)
theorem cuts (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (s : OperandId 20) :
    (2≤F.t s → g K f c s+b K f c s≤1+(2-(F.t s-g K f c s))) ∧
    (2≤g K f c s+b K f c s → F.t s≤1+(2-b K f c s)) := by
  classical
  let I:=F.group s; let X:=G K f c s; let Y:=B K f c s; let H:=X∪Y
  have it : I⊆tagged f c:=Finset.filter_subset _ _
  have xt : X⊆tagged f c:=Finset.sdiff_subset.trans Finset.inter_subset_left
  have yf : Y⊆fringe K f c:=Finset.sdiff_subset.trans Finset.inter_subset_left
  have yt (q) (h : q∈Y) : q∉tagged f c:=(Finset.mem_sdiff.mp (yf h)).2
  have ds : Disjoint X Y:=Finset.disjoint_left.mpr (fun q qx qy => yt q qy (xt qx))
  have hc : H.card=X.card+Y.card:=Finset.card_union_of_disjoint ds
  have inside : I∩H⊆X:=by
    intro q qm; obtain ⟨qi,qh⟩:=Finset.mem_inter.mp qm
    exact (Finset.mem_union.mp qh).resolve_right (fun qy => yt q qy (it qi))
  have yi : Y⊆H \ I:=by
    intro q qy; exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ qy,fun qi => yt q qy (it qi)⟩
  have l (p) (pi : p∈I) (q) (qi : q∈I) (ne : p≠q) : ((H.erase p).erase q).card≤1:=by
    have diff : R.toPacking.mate p≠R.toPacking.mate q:=fun eq => ne (R.toPacking.unique (it pi) (it qi) eq)
    apply (Finset.card_le_card (t:=near (R.toPacking.mate p)∩near (R.toPacking.mate q)) _).trans (commonSmall _ _ diff)
    intro v vm; obtain ⟨vq,vp⟩:=Finset.mem_erase.mp vm; obtain ⟨np,vh⟩:=Finset.mem_erase.mp vp
    exact Finset.mem_inter.mpr ⟨F.forces ho pref pi vh np,F.forces ho pref qi vh vq⟩
  have r (p) (ph : p∈H) (q) (qh : q∈H) (ne : p≠q) : ((I.erase p).erase q).card≤1:=by
    let D:=(I.erase p).erase q
    have di : D⊆tagged f c:=(Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans it)
    have inj : (D.image R.toPacking.mate).card=D.card:=Finset.card_image_of_injOn (R.toPacking.unique.mono di)
    have incl : D.image R.toPacking.mate⊆near p∩near q:=by
      intro v vm; obtain ⟨u,ud,rfl⟩:=Finset.mem_image.mp vm
      obtain ⟨uq,ue⟩:=Finset.mem_erase.mp ud; obtain ⟨up,ui⟩:=Finset.mem_erase.mp ue
      exact Finset.mem_inter.mpr ⟨near_mem.mpr (near_mem.mp (F.forces ho pref ui ph up.symm)).symm,
        near_mem.mpr (near_mem.mp (F.forces ho pref ui qh uq.symm)).symm⟩
    exact inj.symm.le.trans ((Finset.card_le_card incl).trans (commonSmall p q ne))
  change (2≤I.card → X.card+Y.card≤1+(2-(I.card-X.card))) ∧ (2≤X.card+Y.card → I.card≤1+(2-Y.card))
  have sizes:=Finset.card_sdiff_add_card_inter I H
  have small:=Finset.card_le_card inside; have extra:=Finset.card_le_card yi
  constructor
  · intro two; have cost:=erasePairBound l two; omega
  · intro two; have cost:=erasePairBound r (by omega); omega
end FreeRoute
end Cached8101.Cross
#print axioms Cached8101.Cross.FreeRoute.cuts

