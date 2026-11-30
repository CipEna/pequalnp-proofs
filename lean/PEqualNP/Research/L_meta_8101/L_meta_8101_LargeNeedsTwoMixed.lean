import PEqualNP.Research.L_meta_8101.L_meta_8101_TripleSectorOverlap
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices

theorem largeNeedsTwoMixed (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c j h} (layout : Broad K f c j h) (nine : 9 ≤ (core K.A K.B c).card)
    (eight : (core K.A K.B (!c)).card = 8) :
    2 ≤ (core K.A K.B c ∩ vertices K.A K.B h).card := by
  classical
  let C := core K.A K.B c
  let W := extraOwners K f (!c)
  let E := C ∩ vertices K.A K.B h
  let D := C \ E
  let L (w) := Split.clients K f c (f w)
  let S (w) := sector K c (f w)
  have size : 9 ≤ C.card := nine
  have wt := (taggedCount ho (!c)).trans five
  have n : W.card + (tagged f (!c)).card = _ := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
  have wc : W.card = 3 := by omega
  by_contra! small
  change E.card < 2 at small
  have dead : Split.clients K f c j = ∅ := by
    by_contra non
    have sub : C ⊆ sector K c j := fun p hp => Finset.mem_inter.mpr ⟨layout.broad hp,mem_sameColor.mpr (coreMem.mp hp).1⟩
    have cap := (Finset.card_le_card sub).trans (activeSix K f c j (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr non)))
    omega
  have cover : C ⊆ E ∪ W.biUnion L := by
    intro p pd
    obtain ⟨s,sd,pc⟩ := Finset.mem_biUnion.mp (Split.routedCover K ho pref c pd)
    rcases Finset.mem_union.mp (Finset.mem_filter.mp sd).1 with sf|su
    · rcases layout.free s sf with eq|eq
      · exact (Finset.notMem_empty p (dead ▸ (show p ∈ Split.clients K f c j from eq ▸ pc))).elim
      · have hit := (Finset.mem_inter.mp (Finset.mem_filter.mp pc).2.1).1
        exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨pd,eq ▸ hit⟩)
    · obtain ⟨w,wu,fw⟩ := Finset.mem_image.mp su
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w,wu,by simpa only [L,fw] using pc⟩)
  have load := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have sum := Finset.card_biUnion_le (s := W) (t := L)
  have ne (w) (_ : w ∈ W) : (L w).card ≤ 3 := Split.clientsCapacity K ho c (f w)
  have cap (w) (ww : w ∈ W) : 2 ≤ (L w).card := by
    have fl := individualFloor (n := fun v => (L v).card) ne (by omega : 8 ≤ ∑ w ∈ W, (L w).card) ww
    omega
  have dz := Finset.card_sdiff_add_card_eq_card (show E ⊆ C from Finset.inter_subset_left)
  have de : 8 ≤ D.card := by change (C \ E).card + E.card = C.card at dz; dsimp only [D]; omega
  have sub : D ⊆ C := Finset.sdiff_subset
  have rows (p) (pd : p ∈ D) : Row K f c D p :=
    outsideRows K ho pref layout sub (sub pd) (fun hp => (Finset.mem_sdiff.mp pd).2 (Finset.mem_inter.mpr ⟨sub pd,hp⟩))
  have clean : Clean K f c D := by
    refine ⟨sub,rows,?_⟩
    have inc : tagged f c \ E ⊆ D ∩ tagged f c := fun p hp => Finset.mem_inter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨taggedInCore ho pref c (Finset.mem_sdiff.mp hp).1,(Finset.mem_sdiff.mp hp).2⟩,(Finset.mem_sdiff.mp hp).1⟩
    have tc := (taggedCount ho c).trans five
    have ce := Finset.card_sdiff_add_card_inter (tagged f c) E
    have le : (tagged f c ∩ E).card ≤ E.card := Finset.card_le_card Finset.inter_subset_right
    have bound := Finset.card_le_card inc
    omega
  let Z := D.filter fun p => (backupsOf K f c p).card ≤ 1
  let T := D \ Z
  have zd : Z ⊆ D := Finset.filter_subset _ _
  have one : Z.card ≤ 1 := sparseRowsAtEight K ho pref clean de (zd.trans sub) (fun p hp => rows p (zd hp)) (fun _ hp => (Finset.mem_filter.mp hp).2)
  have count : T.card + Z.card = D.card := Finset.card_sdiff_add_card_eq_card zd
  apply (show ¬ T.card ≤ 6 by omega)
  apply tripleSectorOverlap W T S wc
  · intro w ww
    exact (Split.twoClientShape K f c (f w) (cap w ww)).imp_right (fun ⟨a,_,s⟩ => ⟨a,s⟩)
  · intro p pt
    obtain ⟨pd,no⟩ := Finset.mem_sdiff.mp pt
    have need : 2 ≤ (backupsOf K f c p).card := by
      by_contra! weak
      exact no (Finset.mem_filter.mpr ⟨pd,by omega⟩)
    apply need.trans (Finset.card_le_card ?_)
    intro w hw
    obtain ⟨wu,ph⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨wu,Finset.mem_inter.mpr ⟨ph,mem_sameColor.mpr (coreMem.mp (sub pd)).1⟩⟩

end Cached8101.Restricted
#print axioms Cached8101.Restricted.largeNeedsTwoMixed

