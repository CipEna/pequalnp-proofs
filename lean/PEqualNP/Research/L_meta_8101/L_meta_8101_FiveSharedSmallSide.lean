import PEqualNP.Research.L_meta_8101.L_meta_8101_LargePairAccounting
namespace Cached8101
open SixCore (core coreMem taggedInCore)

def smallSideFivePairs := boundedFivePairs.filter fun ab => ab.1 ≤ 9

theorem smallSideTable : smallSideFivePairs =
  [(7,9),(7,10),(8,8),(8,9),(8,10),(8,11),(9,9),(9,10),(9,11)] := by decide

theorem fiveHasSmallSide (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (c : Bool) :
    let a := (core K.A K.B c).card
    let b := (core K.A K.B (!c)).card
    (min a b,max a b) ∈ smallSideFivePairs := by
  have m := fiveWithinTable K ho pref five c
  apply List.mem_filter.mpr
  refine ⟨m,decide_eq_true ?_⟩
  by_contra! big
  have both := lt_min_iff.mp big
  exact Restricted.noTwoLarge K ho pref five c (by omega) (by omega)

set_option maxRecDepth 4096 in
theorem smallSideOrderedCount : countPairs (fun a b => fiveTest a b && decide (max a b ≤ 11) && decide (min a b ≤ 9)) = 16 := by decide

theorem remainingAfterSmallSide : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20),
    (∀ v, Owns K.A K.B v (f v)) ∧ PrefersSingles K.A K.B f ∧ CapacityBounds K (paired f).card ∧
    (6 ≤ (paired f).card ∨ ((paired f).card = 5 ∧ ∀ c,
      let a := (core K.A K.B c).card
      let b := (core K.A K.B (!c)).card
      (min a b,max a b) ∈ smallSideFivePairs)) := by
  rw [fiveSharedRemainder]
  constructor
  · rintro h ⟨K,f,ho,pref,_,h'⟩
    apply h
    rcases h' with hi|⟨hi,_⟩ <;> exact ⟨K,f,ho,pref,by omega⟩
  · rintro h ⟨K,f,ho,pref,lo⟩
    apply h
    refine ⟨K,f,ho,pref,capacityBounds K ho pref lo,?_⟩
    by_cases eq : (paired f).card = 5
    · exact .inr ⟨eq,fiveHasSmallSide K ho pref eq⟩
    · exact .inl (by omega)
end Cached8101
#print axioms Cached8101.fiveHasSmallSide
#print axioms Cached8101.remainingAfterSmallSide
#print axioms Cached8101.smallSideOrderedCount
