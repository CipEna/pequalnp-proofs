import PEqualNP.Research.L_meta_8101.L_meta_8101_P11TwoCuts
namespace Cached8101.Cross.FreeRoute
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] near vertices core
set_option maxHeartbeats 700000
variable {K : Candidate} {f : V→OperandId 20} {c : Bool} {R : ProfileRoute K f c} (F : FreeRoute K f c R)

theorem limits (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (s : OperandId 20)
    {d r : Nat} (col : ∀m∈core K.A K.B (!c),degree (core K.A K.B c) m≤d)
    (row : ∀q∈core K.A K.B c,degree (core K.A K.B (!c)) q≤r) :
    (0<F.t s → g K f c s+b K f c s≤d+1) ∧
    (g K f c s<F.t s → g K f c s+b K f c s≤d) ∧
    (0<g K f c s → F.t s≤r+1) ∧ (0<b K f c s → F.t s≤r) := by
  classical
  let I:=F.group s; let X:=G K f c s; let Y:=B K f c s; let H:=X∪Y
  let A:=core K.A K.B c; let O:=core K.A K.B (!c)
  have it : I⊆tagged f c:=Finset.filter_subset _ _
  have xt : X⊆tagged f c:=Finset.sdiff_subset.trans Finset.inter_subset_left
  have yf : Y⊆fringe K f c:=Finset.sdiff_subset.trans Finset.inter_subset_left
  have yt (q) (h : q∈Y) : q∉tagged f c:=(Finset.mem_sdiff.mp (yf h)).2
  have ds : Disjoint X Y:=Finset.disjoint_left.mpr (fun q qx qy => yt q qy (xt qx))
  have hc : H.card=X.card+Y.card:=Finset.card_union_of_disjoint ds
  have ha : H⊆A:=Finset.union_subset (xt.trans (taggedInCore ho pref c)) (yf.trans Finset.sdiff_subset)
  have each (p) (pi : p∈I) : (H.erase p).card≤d:=by
    have sub : H.erase p⊆A.filter (fun q => q∈near (R.toPacking.mate p)):=by
      intro q qm; obtain ⟨ne,qh⟩:=Finset.mem_erase.mp qm
      exact Finset.mem_filter.mpr ⟨ha qh,F.forces ho pref pi qh ne⟩
    exact (Finset.card_le_card sub).trans (col _ (taggedInCore ho pref _ (R.toPacking.mates p (it pi))))
  have rev (q) (qh : q∈H) : (I.erase q).card≤r:=by
    let D:=I.erase q
    have di : D⊆tagged f c:=(Finset.erase_subset _ _).trans it
    have eq : (D.image R.toPacking.mate).card=D.card:=Finset.card_image_of_injOn (R.toPacking.unique.mono di)
    have sub : D.image R.toPacking.mate⊆O.filter (fun m => m∈near q):=by
      intro y ym; obtain ⟨p,pe,rfl⟩:=Finset.mem_image.mp ym
      obtain ⟨ne,pi⟩:=Finset.mem_erase.mp pe
      exact Finset.mem_filter.mpr ⟨taggedInCore ho pref _ (R.toPacking.mates _ (it pi)),near_mem.mpr (near_mem.mp (F.forces ho pref pi qh ne.symm)).symm⟩
    exact eq.symm.le.trans ((Finset.card_le_card sub).trans (row q (ha qh)))
  change (0<I.card → X.card+Y.card≤d+1) ∧ (X.card<I.card → X.card+Y.card≤d) ∧ (0<X.card → I.card≤r+1) ∧ (0<Y.card → I.card≤r)
  refine ⟨?_,?_,?_,?_⟩
  · intro nz; obtain ⟨p,pi⟩:=Finset.card_pos.mp nz
    have lim:=each p pi; rw [Finset.card_erase_eq_ite] at lim; split at lim <;> omega
  · intro more
    obtain ⟨p,pi,notx⟩:=Finset.not_subset.mp (show ¬I⊆X from fun sub => (Nat.not_le_of_lt more) (Finset.card_le_card sub))
    have no : p∉H:=fun hp => yt _ ((Finset.mem_union.mp hp).resolve_left notx) (it pi)
    have lim:=each p pi; rw [Finset.erase_eq_of_notMem no] at lim; omega
  · intro nz; obtain ⟨q,qx⟩:=Finset.card_pos.mp nz
    have lim:=rev q (Finset.mem_union_left _ qx); rw [Finset.card_erase_eq_ite] at lim; split at lim <;> omega
  · intro nz; obtain ⟨q,qy⟩:=Finset.card_pos.mp nz
    have lim:=rev q (Finset.mem_union_right _ qy)
    rwa [Finset.erase_eq_of_notMem (fun qi => yt q qy (it qi))] at lim
end Cached8101.Cross.FreeRoute
#print axioms Cached8101.Cross.FreeRoute.limits

