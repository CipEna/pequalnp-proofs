import PEqualNP.Research.L_meta_8101.L_meta_8101_EightCoreRoutes
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)

theorem mixedCommonCenter (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c j h} (layout : Broad K f c j h) (large : 9 ≤ (core K.A K.B c).card)
    (hit : ¬ Disjoint (core K.A K.B c) (vertices K.A K.B h)) (two : 2 ≤ (sector K (!c) h).card) :
    ∃! e, e ∈ core K.A K.B c ∧ e ∉ vertices K.A K.B h ∧ sector K (!c) h ⊆ near e := by
  classical
  let C := core K.A K.B c
  let Z := C.filter fun e => sector K (!c) h ⊆ near e
  have subZ : Z ⊆ C := Finset.filter_subset _ _
  have cap : Z.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro y hy z hz
    by_contra diff
    have sub : sector K (!c) h ⊆ near y ∩ near z := fun p hp =>
      Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hy).2 hp,(Finset.mem_filter.mp hz).2 hp⟩
    have lim := (Finset.card_le_card sub).trans (commonSmall y z diff)
    omega
  have tags := (taggedCount ho c).trans five
  have rows (p) (pd : p ∈ C) : Row K f c (C \ Z) p := by
    apply rowOfBroad K ho pref layout Finset.sdiff_subset pd
    intro q hq _ sees
    obtain ⟨qd,out⟩ := Finset.mem_sdiff.mp (Finset.mem_erase.mp hq).2
    apply out
    exact Finset.mem_filter.mpr ⟨qd,fun y hy => near_mem.mpr (sees y hy)⟩
  have taggedIn : tagged f c ⊆ C := taggedInCore ho pref c
  obtain ⟨p,pd,ph⟩ := Finset.not_disjoint_iff.mp hit
  have pos : Z.Nonempty := by
    by_contra empty
    have eq := Finset.not_nonempty_iff_eq_empty.mp empty
    have om (u) (hu : u ∈ C) : Row K f c C u := by simpa only [eq,Finset.sdiff_empty] using rows u hu
    have t : 4 ≤ (C ∩ tagged f c).card := by rw [Finset.inter_eq_right.mpr taggedIn]; omega
    have b := rowNeedsTwo K ho pref Finset.Subset.rfl om t large pd (om p pd)
    have small := onlyOneBackup K ho layout pd ph
    omega
  obtain ⟨e,ze⟩ := pos
  have eq := Finset.card_le_one.mp cap
  obtain ⟨ed,cover⟩ := Finset.mem_filter.mp ze
  have rem := Finset.card_sdiff_add_card_eq_card subZ
  have eight : 8 ≤ (C \ Z).card := by change 9 ≤ C.card at large; omega
  have cleanTags : 4 ≤ ((C \ Z) ∩ tagged f c).card := by
    have sub : tagged f c \ Z ⊆ (C \ Z) ∩ tagged f c := fun x hx => Finset.mem_inter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨taggedIn (Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩,(Finset.mem_sdiff.mp hx).1⟩
    have cnt := Finset.card_sdiff_add_card_inter (tagged f c) Z
    have le := Finset.card_le_card sub
    have up : (tagged f c ∩ Z).card ≤ Z.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have missing : e ∉ vertices K.A K.B h := by
    intro used
    have thin := onlyOneBackup K ho layout ed used
    obtain ⟨y,hy,oy⟩ := otherOnOwned ho ed
    obtain ⟨X,xu,_,att,om⟩ := rows e ed
    have inc : X ⊆ backupsOf K f c e := fun x hx => Finset.mem_filter.mpr ⟨xu hx,att x hx⟩
    have n := Finset.card_le_card inc
    have sz := Finset.card_insert_le y X
    have w : (insert y X).card ≤ 2 := by omega
    have b := eightArbitraryPair K ho pref Finset.sdiff_subset (fun u hu => rows u (Finset.mem_sdiff.mp hu).1) cleanTags eight w
    have sub : C \ Z ⊆ (C \ Z) ∩ (insert y X).biUnion near := by
      intro u hu
      have ue : u ≠ e := fun eq => (Finset.mem_sdiff.mp hu).2 (eq ▸ ze)
      refine Finset.mem_inter.mpr ⟨hu,?_⟩
      rcases om u (Finset.mem_erase.mpr ⟨ue,hu⟩) with own|⟨a,ax,ua,_⟩
      · exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_insert_self _ _,near_mem.mpr (own y hy (boolOpposite (Ne.symm oy))).symm⟩
      · exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_insert_of_mem ax,ua⟩
    have le := (Finset.card_le_card sub).trans b
    omega
  exact ⟨e,⟨ed,missing,cover⟩,fun u ⟨ud,_,uc⟩ => eq u (Finset.mem_filter.mpr ⟨ud,uc⟩) e ze⟩
end Cached8101.Restricted
#print axioms Cached8101.Restricted.mixedCommonCenter

