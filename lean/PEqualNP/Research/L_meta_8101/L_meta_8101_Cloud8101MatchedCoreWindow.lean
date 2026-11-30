import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101EightCoreWindow
import PEqualNP.Research.L_meta_8101.L_meta_8101_TenEightDeletionFrame
import PEqualNP.Research.L_meta_8101.L_meta_8101_TenPencilReservoir
namespace Cached8101
open SixCore (core)
def MatchedCoreWindow (K : Candidate) (f : V → OperandId 20) (S : Finset V) :=
  EightCoreGeometry K f S ∧ ∀ c, (core K.A K.B c).card=10 → (core K.A K.B (!c)).card=8 →
    Nonempty (Restricted.TenPool K f c) ∧ (∀ T : Restricted.TenPool K f c, (Restricted.thinSecondaries K f c T.frame.j).card≤1) ∧ (7≤(paired f).card →
      (Restricted.uncoveredRows K f c).card+(pureSigns K f c).card+3≤(paired f).card)
theorem matchedCoreWindowRemainder : CachedTarget ↔ ¬∃ (K : Candidate) (f : V → OperandId 20) (S : Finset V), MatchedCoreWindow K f S := by
  constructor
  · rintro target ⟨K,_⟩
    exact target 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none
    apply eightCoreRemainder.mpr
    rintro ⟨K,f,S,g⟩
    have w := g.1.1.1.1.1.1
    have ho := w.1
    have pref := w.2.1
    have tight := w.2.2.1.tight
    refine none ⟨K,f,S,g,?_⟩
    intro c a b
    obtain ⟨T⟩ := Restricted.tenEightPool K ho pref tight a b
    exact ⟨⟨T⟩,fun R => Restricted.oneThinSecondary K ho pref a R,fun seven => Restricted.absentPencilCount K ho pref tight seven a T⟩
end Cached8101
#print axioms Cached8101.eightCoreWindow
#print axioms Cached8101.matchedCoreWindowRemainder
