import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveSharedEightCoreCheckpoint
import PEqualNP.Research.L_meta_8101.L_meta_8101_EqualEightPlane
namespace Cached8101
open SixCore (core)

def EqualEightObligation (K : Candidate) := ∀ c,
    (core K.A K.B c).card = 8 → (core K.A K.B (!c)).card = 8 →
    ∃ m : EQ8.Model, EQ8.Rules m ∧ EQ8.Ordering m

theorem resumeCheckpoint : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20),
    (∀ v, Owns K.A K.B v (f v)) ∧ PrefersSingles K.A K.B f ∧ CapacityBounds K (paired f).card ∧
    (6 ≤ (paired f).card ∨ ((paired f).card = 5 ∧ FiveLayoutBounds K f ∧ EightCoreConditions K f ∧ EqualEightObligation K)) := by
  rw [remainingAfterEightCore]
  constructor
  · rintro h ⟨K,f,ho,pref,cap,p⟩
    exact h ⟨K,f,ho,pref,cap,p.imp_right (fun ⟨five,old,geom,_⟩ => ⟨five,old,geom⟩)⟩
  · rintro h ⟨K,f,ho,pref,cap,p⟩
    exact h ⟨K,f,ho,pref,cap,p.imp_right (fun ⟨five,old,geom⟩ =>
      ⟨five,old,geom,EQ8.squareProducesModel K ho pref five⟩)⟩
end Cached8101
#print axioms Cached8101.resumeCheckpoint
#print axioms Cached8101.sevenNineFalse
#print axioms Cached8101.EQ8.squareProducesModel
#print axioms Cached8101.postSevenNineOrderedCount

