import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveMixedPlane
import PEqualNP.Research.L_meta_8101.L_meta_8101_UniquePureEleven
namespace Cached8101
open SixCore (core coreMem)

theorem someUniquePure (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) : ∃ c j, pureSigns K f c = {j} := by
  have pos (c : Bool) := Finset.card_pos.mpr (pureNonempty K ho pref five c)
  by_cases one : (pureSigns K f true).card = 1
  · exact ⟨true,Finset.card_eq_one.mp one⟩
  have sum := freePartition K f false
  change (freeFor K f false).card + (pureSigns K f true).card = _ at sum
  have total : (unusedSigns f).card + 2 = (paired f).card := sharedUnusedCount ho
  have sub := Finset.card_le_card (pureSubsetFree (K := K) (f := f) (c := false))
  exact ⟨false,Finset.card_eq_one.mp (by have := pos true; have := pos false; omega)⟩

theorem fiveSharedCoreBounds (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) :
    (∀ c, 6 ≤ (core K.A K.B c).card) ∧
    (∀ c, (core K.A K.B c).card = 6 → 8 ≤ (core K.A K.B (!c)).card) ∧
    ∃ c, (core K.A K.B c).card ≤ 11 := by
  have low := fiveNeedsSix K ho pref five
  obtain ⟨c,j,one⟩ := someUniquePure K ho pref five
  refine ⟨low,?_,c,uniquePureEleven K ho pref one (by have n := (taggedCount ho c).trans five; omega)⟩
  intro d six
  by_contra! small
  have eq : (core K.A K.B (!d)).card = 6 ∨ (core K.A K.B (!d)).card = 7 := by have := low (!d); omega
  rcases eq with other | other
  · apply fiveNoSixSquare K ho pref five
    intro b
    by_cases bd : b = d
    · exact bd ▸ six
    · exact (boolOpposite (Ne.symm bd)) ▸ other
  · exact FiveSixSeven.noSixSeven K ho pref five six other

end Cached8101
#print axioms Cached8101.fiveSharedCoreBounds
