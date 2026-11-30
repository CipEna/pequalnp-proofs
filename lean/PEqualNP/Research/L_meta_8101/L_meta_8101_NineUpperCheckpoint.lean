import PEqualNP.Research.L_meta_8101.L_meta_8101_TenCoreExclusion
import PEqualNP.Research.L_meta_8101.L_meta_8101_TenUpperCheckpoint
namespace Cached8101
open SixCore (core)

/-- The four-shared branch permits only the ordered pairs (8,9), (9,8) and (9,9). -/
theorem refinedNineUpper (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) :
    (∀ c, 8 ≤ (core K.A K.B c).card ∧ (core K.A K.B c).card ≤ 9) ∧
    ∃ c, (core K.A K.B c).card = 9 := by
  obtain ⟨bounds,high⟩ := refinedTenUpper K ho pref four
  have caps (c : Bool) : (core K.A K.B c).card ≤ 9 := by
    by_contra! above
    exact tenCoreExcluded K ho pref four (c := c) (by have := (bounds c).2; omega) (bounds (!c)).1
  obtain ⟨c,hc⟩ := high
  exact ⟨fun d => ⟨(bounds d).1,caps d⟩,c,by have := caps c; omega⟩

end Cached8101
#print axioms Cached8101.refinedNineUpper
