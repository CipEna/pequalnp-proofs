import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveSquarePlane
namespace Cached8101
open SixCore (core)

/-- Five shared operands require at least seven core vertices on each side,
at least eight on one side, and at most eleven on one side. -/
theorem fiveSharedAfterSevenSquare (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) :
    (∀ c, 7 ≤ (core K.A K.B c).card) ∧ (∃ c, 8 ≤ (core K.A K.B c).card) ∧
    ∃ c, (core K.A K.B c).card ≤ 11 := by
  obtain ⟨floor,ceiling⟩ := fiveSharedSevenFloor K ho pref five
  refine ⟨floor,?_,ceiling⟩
  by_contra! small
  exact FiveSquare.noFiveSevenSquare K ho pref five (fun c => by have := floor c; have := small c; omega)

theorem remainingAfterFiveSevenSquare : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20),
    (∀ v, Owns K.A K.B v (f v)) ∧ PrefersSingles K.A K.B f ∧
    (6 ≤ (paired f).card ∨ ((paired f).card = 5 ∧
      (∀ c, 7 ≤ (core K.A K.B c).card) ∧ (∃ c, 8 ≤ (core K.A K.B c).card) ∧
      ∃ c, (core K.A K.B c).card ≤ 11)) := by
  rw [fiveSharedRemainder]
  constructor
  · rintro none ⟨K,f,ho,pref,sizes⟩
    apply none
    refine ⟨K,f,ho,pref,?_⟩
    rcases sizes with six|⟨five,_⟩ <;> omega
  · rintro none ⟨K,f,ho,pref,lo⟩
    apply none
    refine ⟨K,f,ho,pref,?_⟩
    by_cases five : (paired f).card = 5
    · exact .inr ⟨five,fiveSharedAfterSevenSquare K ho pref five⟩
    · exact .inl (by omega)

end Cached8101
#print axioms Cached8101.fiveSharedAfterSevenSquare
#print axioms Cached8101.remainingAfterFiveSevenSquare
