import PEqualNP.Research.L_meta_8101.L_meta_8101_EightElevenExcluded
namespace Cached8101
open SixCore (core coreMem taggedInCore)

def keepSeven (ab : Nat × Nat) : Bool := decide (ab ≠ (7,10) ∧ ab ≠ (8,11))
def sevenCasePairs := smallSideFivePairs.filter keepSeven

theorem sevenCaseTable : sevenCasePairs = [(7,9),(8,8),(8,9),(8,10),(9,9),(9,10),(9,11)] := by decide

theorem fiveHasSevenCases (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (c : Bool) :
    let a := (core K.A K.B c).card
    let b := (core K.A K.B (!c)).card
    (min a b,max a b) ∈ sevenCasePairs := by
  let a := (core K.A K.B c).card
  let b := (core K.A K.B (!c)).card
  apply List.mem_filter.mpr
  refine ⟨fiveHasSmallSide K ho pref five c,decide_eq_true ?_⟩
  change (min a b,max a b) ≠ (7,10) ∧ (min a b,max a b) ≠ (8,11)
  have x (eq : a = 10) (opp : b = 7) := Restricted.sevenTenFalse K ho pref five c eq opp
  have y (eq : b = 10) (opp : a = 7) := Restricted.sevenTenFalse K ho pref five (!c) eq (by simpa only [Bool.not_not] using opp)
  have z (eq : a = 11) (opp : b = 8) := Restricted.eightElevenFalse K ho pref five c eq opp
  have w (eq : b = 11) (opp : a = 8) := Restricted.eightElevenFalse K ho pref five (!c) eq (by simpa only [Bool.not_not] using opp)
  by_cases ab : a ≤ b
  · rw [min_eq_left ab,max_eq_right ab]
    exact ⟨fun e => y (Prod.mk.inj e).2 (Prod.mk.inj e).1,fun e => w (Prod.mk.inj e).2 (Prod.mk.inj e).1⟩
  · have ba : b ≤ a := by omega
    rw [min_eq_right ba,max_eq_left ba]
    exact ⟨fun e => x (Prod.mk.inj e).2 (Prod.mk.inj e).1,fun e => z (Prod.mk.inj e).2 (Prod.mk.inj e).1⟩

set_option maxRecDepth 4096 in
theorem sixAndSevenOrderedCount : countPairs (fun a b => fiveTest a b && decide (max a b ≤ 11) && decide (min a b ≤ 9) && keepSeven (min a b,max a b)) = 12 := by decide

theorem remainingAfterSevenCases : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20),
    (∀ v, Owns K.A K.B v (f v)) ∧ PrefersSingles K.A K.B f ∧ CapacityBounds K (paired f).card ∧
    (6 ≤ (paired f).card ∨ ((paired f).card = 5 ∧ ∀ c,
      let a := (core K.A K.B c).card
      let b := (core K.A K.B (!c)).card
      (min a b,max a b) ∈ sevenCasePairs)) := by
  rw [fiveSharedRemainder]
  constructor
  · rintro h ⟨K,f,ho,pref,_,h'⟩
    apply h
    rcases h' with hi|⟨hi,_⟩ <;> exact ⟨K,f,ho,pref,by omega⟩
  · rintro h ⟨K,f,ho,pref,lo⟩
    apply h
    refine ⟨K,f,ho,pref,capacityBounds K ho pref lo,?_⟩
    by_cases eq : (paired f).card = 5
    · exact .inr ⟨eq,fiveHasSevenCases K ho pref eq⟩
    · exact .inl (by omega)
end Cached8101
#print axioms Cached8101.fiveHasSevenCases
#print axioms Cached8101.remainingAfterSevenCases
#print axioms Cached8101.sixAndSevenOrderedCount
