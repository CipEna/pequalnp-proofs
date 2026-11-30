import PEqualNP.Research.L_meta_8101.L_meta_8101_ElevenCoreExclusion
import PEqualNP.Research.L_meta_8101.L_meta_8101_EightSquareCheckpoint
namespace Cached8101
open SixCore (core)

/-- The exactly-four-shared branch has both counts between eight and ten and
at least one count of nine or more. -/
theorem refinedTenUpper (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) :
    (∀ c, 8 ≤ (core K.A K.B c).card ∧ (core K.A K.B c).card ≤ 10) ∧
    ∃ c, 9 ≤ (core K.A K.B c).card := by
  obtain ⟨bounds,nine⟩ := refinedEightSquare K ho pref four
  refine ⟨fun c => ⟨(bounds c).1,?_⟩,nine⟩
  by_contra! above
  have eq : (core K.A K.B c).card = 11 := by have := (bounds c).2; omega
  exact elevenCoreExcluded K ho pref four c eq (bounds (!c)).1

/-- Every remaining color class is within two vertices of the union of two
neighborhoods belonging to unpaired opposite owners. -/
theorem remainingPencilCover (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) (c : Bool) :
    ∃ X ⊆ core K.A K.B (!c) \ tagged f (!c), X.card ≤ 2 ∧
      (core K.A K.B c \ X.biUnion near).card ≤ 2 := by
  obtain ⟨bounds,_⟩ := refinedTenUpper K ho pref four
  have count := (taggedCount ho c).trans four
  have diff := Finset.card_sdiff_add_card_eq_card (SixCore.taggedInCore ho pref c)
  exact nearTwoBackupPencils K ho pref four c
    (by have := (bounds c).2; have := (bounds (!c)).1; omega)
    (by have := (bounds (!c)).1; omega)

end Cached8101
#print axioms Cached8101.refinedTenUpper
#print axioms Cached8101.remainingPencilCover
