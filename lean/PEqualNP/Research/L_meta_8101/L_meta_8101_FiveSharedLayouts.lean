import PEqualNP.Research.L_meta_8101.L_meta_8101_PureLayoutRestrictions
import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenNineInactive
import PEqualNP.Research.L_meta_8101.L_meta_8101_EightSecant
namespace Cached8101
open SixCore (core coreMem taggedInCore)
def FiveLayoutBounds (K : Candidate) (f : V → OperandId 20) : Prop := ∀ c,
  let a := (core K.A K.B c).card
  let b := (core K.A K.B (!c)).card
  (min a b,max a b) ∈ tenCeilingPairs ∧
  (9 ≤ a → b ≤ 9 → (pureSigns K f (!c)).card = 1) ∧
  (a = 9 → b = 7 → 2 ≤ (pureSigns K f c).card) ∧
  (10 ≤ a → b ≤ 9 → ∀ j h, Restricted.Frame K f c j h → pureSigns K f c = {j} →
    ¬ Disjoint (core K.A K.B c) (vertices K.A K.B h) ∧ (sector K (!c) h).card = 1)

theorem fiveLayouts (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5) :
    FiveLayoutBounds K f := fun c => ⟨fiveWithinTenTable K ho pref five c,
      Restricted.uniquePureAcrossLarge K ho pref five,Restricted.sevenNineTwoPure K ho pref five,
      fun a b _ _ fr u => Restricted.tenExceptionalShape K ho pref five fr a b u⟩

theorem remainingAfterLayouts : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20),
    (∀ v, Owns K.A K.B v (f v)) ∧ PrefersSingles K.A K.B f ∧ CapacityBounds K (paired f).card ∧
    (6 ≤ (paired f).card ∨ ((paired f).card = 5 ∧ FiveLayoutBounds K f)) := by
  rw [fiveSharedRemainder]
  constructor
  · rintro h ⟨K,f,ho,pref,_,h'⟩
    apply h
    rcases h' with hi|⟨hi,_⟩ <;> exact ⟨K,f,ho,pref,by omega⟩
  · rintro h ⟨K,f,ho,pref,lo⟩
    apply h
    refine ⟨K,f,ho,pref,capacityBounds K ho pref lo,?_⟩
    by_cases eq : (paired f).card = 5
    · exact .inr ⟨eq,fiveLayouts K ho pref eq⟩
    · exact .inl (by omega)
end Cached8101
#print axioms Cached8101.remainingAfterLayouts

