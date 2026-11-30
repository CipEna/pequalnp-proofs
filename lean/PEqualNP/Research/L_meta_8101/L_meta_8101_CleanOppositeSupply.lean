import PEqualNP.Research.L_meta_8101.L_meta_8101_DeletionPencils
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)

theorem allTags (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (c : Bool) : (core K.A K.B c ∩ tagged f c).card = 5 := by
  rw [Finset.inter_eq_right.mpr (taggedInCore ho pref c),taggedCount ho c,five]

theorem cleanSmallOpposite (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) {c} (om : Split.Omissions K f c)
    (large : 10 ≤ (core K.A K.B c).card) : (core K.A K.B (!c)).card ≤ 9 := by
  classical
  let d := !c
  let F := freeFor K f d
  let U := unpairedCoreSigns K f d
  let D := core K.A K.B d
  let L := Split.clients K f d
  have tags := (taggedCount ho c).trans five
  have count := cleanTen K ho pref (c := c) (D := core K.A K.B c) Finset.Subset.rfl om (by rw [allTags K ho pref five]; decide)
  have rem := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref c)
  have countU : U.card ≤ 5 := by
    have le : U.card ≤ (core K.A K.B c \ tagged f c).card := by
      simpa only [U,d,unpairedCoreSigns,Bool.not_not] using (Finset.card_image_le (s := core K.A K.B c \ tagged f c) (f := f))
    omega
  have one (s) (su : s ∈ U) : (L s).card ≤ 1 := by
    change s ∈ (core K.A K.B (!(!c)) \ tagged f (!(!c))).image f at su
    simp only [Bool.not_not] at su
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp su
    have sub : L (f p) ⊆ sector K d (f p) := fun q hq => (Finset.mem_filter.mp hq).2.1
    exact (Finset.card_le_card sub).trans (Split.tenThinOwners K ho pref c om (by omega) large (Finset.mem_sdiff.mp hp).1)
  have uc := Finset.card_biUnion_le_card_mul U L 1 one
  have fw : F.card ≤ 2 := fiveFreeWidth K ho pref five d
  by_contra! big
  obtain ⟨s,sf,small⟩ : ∃ s ∈ F, (L s).card ≤ 1 := by
    by_contra! many
    have cap := (Finset.card_le_card (coreInFree K ho d)).trans (Split.twoClientUnionSize K f d F many)
    change 9 < D.card at big
    change D.card ≤ _ at cap
    omega
  have er := Finset.card_erase_add_one sf
  have fc := Finset.card_biUnion_le_card_mul (F.erase s) L 3 (fun t _ => Split.clientsCapacity K ho d t)
  have split : F.biUnion L = L s ∪ (F.erase s).biUnion L := by
    conv_lhs => rw [← Finset.insert_erase sf,Finset.biUnion_insert]
  have fcap := Finset.card_union_le (L s) ((F.erase s).biUnion L)
  rw [← split] at fcap
  have monotone {α β : Type} [DecidableEq β] {S T : Finset α} (C : α → Finset β) (sub : S ⊆ T) : S.biUnion C ⊆ T.biUnion C := by
    intro p hp
    obtain ⟨i,hi,hit⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_biUnion.mpr ⟨i,sub hi,hit⟩
  have inc : pencilDestinations K f d ⊆ F ∪ U := Finset.filter_subset _ _
  have cover := (Split.routedCover K ho pref d).trans (monotone L inc)
  rw [Finset.union_biUnion] at cover
  have lim := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  change D.card ≤ _ at lim
  change 9 < D.card at big
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.cleanSmallOpposite
