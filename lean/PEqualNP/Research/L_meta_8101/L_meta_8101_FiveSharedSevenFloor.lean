import PEqualNP.Research.L_meta_8101.L_meta_8101_ReverseSixPlane
namespace Cached8101
open SixCore (core)

theorem fiveSharedSevenFloor (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) :
    (∀ c, 7 ≤ (core K.A K.B c).card) ∧ ∃ c, (core K.A K.B c).card ≤ 11 := by
  obtain ⟨floor,against,upper⟩ := fiveSharedCoreBounds K ho pref five
  refine ⟨?_,upper⟩
  intro c
  by_contra! low
  have six : (core K.A K.B c).card = 6 := by have := floor c; omega
  exact SixReverse.noSixAgainstEightOrMore K ho pref five (c := !c) (by simpa using six) (against c six)

end Cached8101
#print axioms Cached8101.fiveSharedSevenFloor
