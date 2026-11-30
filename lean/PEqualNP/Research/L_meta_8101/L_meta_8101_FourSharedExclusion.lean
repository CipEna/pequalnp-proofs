import PEqualNP.Research.L_meta_8101.L_meta_8101_MixedNineExclusion
import PEqualNP.Research.L_meta_8101.L_meta_8101_NineSquareExclusion
import PEqualNP.Research.L_meta_8101.L_meta_8101_NineUpperCheckpoint
namespace Cached8101
open SixCore (core)

theorem noFourShared (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) : False := by
  obtain ⟨bounds,c,nine⟩ := refinedNineUpper K ho pref four
  by_cases opp : (core K.A K.B (!c)).card = 9
  · exact noNineSquare K ho pref four c nine opp
  · exact noMixedNine K ho pref four c nine (by obtain ⟨lo,hi⟩ := bounds (!c); omega)

theorem atLeastFiveShared (K : Candidate) : ∃ f : V → OperandId 20,
    (∀ v, Owns K.A K.B v (f v)) ∧ PrefersSingles K.A K.B f ∧ 5 ≤ (paired f).card := by
  obtain ⟨f,ho,pref,atLeast⟩ := atLeastFourMixed K.disjoint K.width K.covers
  have ne : (paired f).card ≠ 4 := noFourShared K ho pref
  have five : 5 ≤ (paired f).card := by omega
  exact ⟨f,ho,pref,five⟩

/-- The precise remaining obligation for the cached statement. -/
theorem fiveSharedRemainder : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20),
    (∀ v, Owns K.A K.B v (f v)) ∧ PrefersSingles K.A K.B f ∧ 5 ≤ (paired f).card := by
  constructor
  · rintro solved ⟨K,_⟩
    exact solved 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro absent
    apply exactRemainder.mpr
    rintro ⟨K,_⟩
    exact absent ⟨K,atLeastFiveShared K⟩

end Cached8101
#print axioms Cached8101.noFourShared
#print axioms Cached8101.atLeastFiveShared
#print axioms Cached8101.fiveSharedRemainder
