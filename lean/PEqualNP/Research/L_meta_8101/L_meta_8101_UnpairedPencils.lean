import PEqualNP.Research.L_meta_8101.L_meta_8101_CoreBackupOwner
namespace Cached8101
open SixCore (core coreMem taggedInCore onlyThreeMeet unionSize coverByThree)

/-- Two unpaired opposite vertices whose pencils cover all but two vertices
of an eleven-vertex core would force the same partner for two different tags. -/
theorem twoPencilsImpossible (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) (c : Bool) (X : Finset V)
    (hx : X ⊆ core K.A K.B (!c) \ tagged f (!c)) (width : X.card ≤ 2)
    (size : (core K.A K.B c).card = 11)
    (leftover : (core K.A K.B c \ X.biUnion near).card ≤ 2) : False := by
  classical
  let D := core K.A K.B c
  let S := X.biUnion near
  let R := D \ S
  have small : R.card ≤ 2 := leftover
  have colored : X ⊆ sameColor (!c) := fun w hw =>
    mem_sameColor.mpr (coreMem.mp (Finset.mem_sdiff.mp (hx hw)).1).1
  have cap := unionSize X colored
  change S.card ≤ 4*X.card+1 at cap
  have sum := Finset.card_sdiff_add_card_inter D S
  change R.card + (D ∩ S).card = _ at sum
  have le : (D ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
  change D.card = 11 at size
  have two : X.card = 2 := by omega
  have residual : R.card = 2 := by omega
  have full : S ⊆ D := by
    have eq : D ∩ S = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    intro v hv
    exact (Finset.mem_inter.mp (eq ▸ hv)).1
  let T := tagged f c
  have tsize : T.card = 4 := (taggedCount ho c).trans four
  have tc := Finset.card_sdiff_add_card_inter T R
  have ti : (T ∩ R).card ≤ R.card := Finset.card_le_card Finset.inter_subset_right
  obtain ⟨p,hp,q,hq,pq⟩ := Finset.one_lt_card.mp (show 1 < (T \ R).card by omega)
  have line {z : V} (hz : z ∈ T \ R) : ∃ l, color l = !c ∧ f l = f z ∧ R ⊆ near l := by
    obtain ⟨zt,zr⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨Y,_,wy,covers,l,ly,lc,eq⟩ := coverByThree K.disjoint K.width K.covers ho pref four c zt
    have force : X ⊆ Y := by
      intro a ax
      by_contra absent
      have sub : (near a).erase z ⊆ near a ∩ Y.biUnion near := by
        intro v hv
        obtain ⟨vz,va⟩ := Finset.mem_erase.mp hv
        exact Finset.mem_inter.mpr ⟨va,covers (Finset.mem_erase.mpr
          ⟨vz,full (Finset.mem_biUnion.mpr ⟨a,ax,va⟩)⟩)⟩
      have b := (Finset.card_le_card sub).trans (onlyThreeMeet absent wy)
      rw [Finset.card_erase_eq_ite,nearFive] at b
      split at b <;> omega
    have taggedL : l ∈ tagged f (!c) := by
      apply Finset.mem_filter.mpr
      exact ⟨mem_sameColor.mpr lc,eq ▸ (Finset.mem_filter.mp zt).2⟩
    have lx : l ∉ X := fun h => (Finset.mem_sdiff.mp (hx h)).2 taggedL
    have count := Finset.card_sdiff_add_card_eq_card force
    have once : (Y \ X).card ≤ 1 := by omega
    refine ⟨l,lc,eq,?_⟩
    intro v vr
    obtain ⟨vd,vs⟩ := Finset.mem_sdiff.mp vr
    have vz : v ≠ z := fun e => zr (e ▸ vr)
    obtain ⟨a,ay,va⟩ := Finset.mem_biUnion.mp (covers (Finset.mem_erase.mpr ⟨vz,vd⟩))
    have ax : a ∉ X := fun h => vs (Finset.mem_biUnion.mpr ⟨a,h,va⟩)
    exact (Finset.card_le_one.mp once a (Finset.mem_sdiff.mpr ⟨ay,ax⟩) l (Finset.mem_sdiff.mpr ⟨ly,lx⟩)) ▸ va
  obtain ⟨l,_,lp,rl⟩ := line hp
  obtain ⟨m,_,mq,rm⟩ := line hq
  have cp := mem_sameColor.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).1
  have cq := mem_sameColor.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).1
  have lm : l ≠ m := fun e => pq (sameOwnerInjective ho (cp.trans cq.symm)
    (lp.symm.trans ((congrArg f e).trans mq)))
  have incl : R ⊆ near l ∩ near m := fun v hv => Finset.mem_inter.mpr ⟨rl hv,rm hv⟩
  have b := (Finset.card_le_card incl).trans (commonSmall l m lm)
  omega

end Cached8101
#print axioms Cached8101.twoPencilsImpossible
