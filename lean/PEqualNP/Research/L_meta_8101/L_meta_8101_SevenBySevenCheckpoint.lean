import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenConflict
import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenIndexing

namespace Cached8101

theorem sevenBySevenExcluded {A B : Fin 20 → Finset V} (hr : RepresentsCovers A B)
    {f : V → OperandId 20} (ho : ∀ v, Owns A B v (f v)) (pref : PrefersSingles A B f)
    (four : (paired f).card = 4) (size : ∀ c, (SixCore.core A B c).card = 7) : False := by
  obtain ⟨m,hm⟩ := SevenCore.sevenProducesModel hr ho pref four size
  exact SevenCore.noSevenCore m hm

/-- Necessary count restrictions on a candidate for the exact cached card. -/
theorem refinedSevenCase (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) :
    (∀ c, 6 ≤ (SixCore.core K.A K.B c).card ∧ (SixCore.core K.A K.B c).card ≤ 11) ∧
    (∃ c, 7 ≤ (SixCore.core K.A K.B c).card) ∧
    ¬ ((SixCore.core K.A K.B true).card = 7 ∧ (SixCore.core K.A K.B false).card = 7) := by
  obtain ⟨bounds,atLeastSeven⟩ := refinedFourShared K ho pref four
  refine ⟨bounds,atLeastSeven,?_⟩
  rintro ⟨p,l⟩
  exact sevenBySevenExcluded K.covers ho pref four (by intro c; cases c <;> assumption)

end Cached8101

#print axioms Cached8101.sevenBySevenExcluded
#print axioms Cached8101.refinedSevenCase
