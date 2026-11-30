import PEqualNP.Research.L_meta_8101.L_meta_8101_EightSquarePurity
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)

theorem atMostOneTripleOwner (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c} (om : Split.Omissions K f (!c)) (eight : 8 ≤ (core K.A K.B (!c)).card) :
    ((core K.A K.B (!c)).filter fun w => 3 ≤ (Split.clients K f c (f w)).card).card ≤ 1 := by
  classical
  let D := core K.A K.B (!c)
  have tf := (taggedCount ho (!c)).trans five
  have tags : 4 ≤ (D ∩ tagged f (!c)).card := by rw [Finset.inter_eq_right.mpr (taggedInCore ho pref (!c))]; omega
  apply eightUniqueDeletion eight (corePencilsAtMostFour K ho pref (!c) Finset.Subset.rfl om tags)
    (fun _ => eightArbitraryPair K ho pref Finset.Subset.rfl om tags eight)
  intro w wh
  obtain ⟨wd,triple⟩ := Finset.mem_filter.mp wh
  obtain ⟨X,hx,wid,att,uses⟩ := om w wd
  refine ⟨X,wid,?_⟩
  intro q qd
  by_contra out
  have own := (uses q qd).resolve_right (fun ⟨a,ax,qa,_⟩ => out (Finset.mem_biUnion.mpr ⟨a,ax,qa⟩))
  have line : sector K c (f w) ⊆ near q := by
    intro p hp
    apply near_mem.mpr
    exact own p (Finset.mem_inter.mp hp).1 (by simpa only [Bool.not_not] using mem_sameColor.mp (Finset.mem_inter.mp hp).2)
  have cap := twoOnCorePencilEight K ho pref (c := c) om (by omega) eight (Finset.mem_erase.mp qd).2 line
  omega

theorem mixedMeetsAtMostOne (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c j h} (layout : Broad K f c j h) (large : 9 ≤ (core K.A K.B c).card) (two : 2 ≤ (sector K (!c) h).card) :
    (core K.A K.B c ∩ vertices K.A K.B h).card ≤ 1 := by
  classical
  obtain ⟨y,hy,z,hz,yz⟩ := Finset.one_lt_card.mp two
  let C := core K.A K.B c
  let E := near y ∩ near z
  let D := C \ E
  have cap : E.card ≤ 1 := commonSmall y z yz
  have e := Finset.card_sdiff_add_card_inter C E
  have le : (C ∩ E).card ≤ E.card := Finset.card_le_card Finset.inter_subset_right
  have eight : 8 ≤ D.card := by change 9 ≤ C.card at large; change _ ≤ (C \ E).card; omega
  have rows (p) (pd : p ∈ C) : Row K f c D p := by
    apply rowOfBroad K ho pref layout Finset.sdiff_subset pd
    intro q hq _ sees
    exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hq).2).2 (Finset.mem_inter.mpr
      ⟨near_mem.mpr (sees y hy).symm,near_mem.mpr (sees z hz).symm⟩)
  have clean : Clean K f c D := by
    refine ⟨Finset.sdiff_subset,fun p hp => rows p (Finset.mem_sdiff.mp hp).1,?_⟩
    have sub : tagged f c \ E ⊆ D ∩ tagged f c := fun p hp => Finset.mem_inter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨taggedInCore ho pref c (Finset.mem_sdiff.mp hp).1,(Finset.mem_sdiff.mp hp).2⟩,(Finset.mem_sdiff.mp hp).1⟩
    have count := (taggedCount ho c).trans five
    have total := Finset.card_sdiff_add_card_inter (tagged f c) E
    have ix : (tagged f c ∩ E).card ≤ E.card := Finset.card_le_card Finset.inter_subset_right
    have b := Finset.card_le_card sub
    omega
  exact sparseRowsAtEight K ho pref clean eight Finset.inter_subset_left
    (fun p hp => rows p (Finset.mem_inter.mp hp).1)
    (fun p hp => onlyOneBackup K ho layout (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hp).2)
end Cached8101.Restricted
#print axioms Cached8101.Restricted.atMostOneTripleOwner
#print axioms Cached8101.Restricted.mixedMeetsAtMostOne

