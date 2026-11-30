import PEqualNP.Research.L_meta_8101.L_meta_8101_NineElevenExcluded
import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveSharedSevenCases
namespace Cached8101
open SixCore (core coreMem taggedInCore)

def tenCeilingPairs := sevenCasePairs.filter fun ab => ab.2 ≤ 10
theorem tenCeilingTable : tenCeilingPairs = [(7,9),(8,8),(8,9),(8,10),(9,9),(9,10)] := by decide

theorem fiveWithinTenTable (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (c : Bool) :
    let a := (core K.A K.B c).card
    let b := (core K.A K.B (!c)).card
    (min a b,max a b) ∈ tenCeilingPairs := by
  let a := (core K.A K.B c).card
  let b := (core K.A K.B (!c)).card
  have m := fiveHasSevenCases K ho pref five c
  apply List.mem_filter.mpr
  refine ⟨m,decide_eq_true ?_⟩
  change max a b ≤ 10
  change (min a b,max a b) ∈ sevenCasePairs at m
  rw [sevenCaseTable] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
  have nx (eq : a = 11) (op : b = 9) := Restricted.nineElevenFalse K ho pref five c eq op
  have ny (eq : b = 11) (op : a = 9) := Restricted.nineElevenFalse K ho pref five (!c) eq (by simpa only [Bool.not_not] using op)
  rcases m with m|m|m|m|m|m|m <;> obtain ⟨lo,hi⟩ := m <;> try omega
  by_cases ab : a ≤ b
  · rw [min_eq_left ab] at lo
    rw [max_eq_right ab] at hi
    exact (ny hi lo).elim
  · have ba : b ≤ a := by omega
    rw [min_eq_right ba] at lo
    rw [max_eq_left ba] at hi
    exact (nx hi lo).elim
set_option maxRecDepth 4096 in
theorem tenCoreOrderedCount : countPairs (fun a b => fiveTest a b && decide (max a b ≤ 11) && decide (min a b ≤ 9) && keepSeven (min a b,max a b) && decide (max a b ≤ 10)) = 10 := by decide

theorem remainingAfterTenCeiling : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20),
    (∀ v, Owns K.A K.B v (f v)) ∧ PrefersSingles K.A K.B f ∧ CapacityBounds K (paired f).card ∧
    (6 ≤ (paired f).card ∨ ((paired f).card = 5 ∧ ∀ c,
      let a := (core K.A K.B c).card
      let b := (core K.A K.B (!c)).card
      (min a b,max a b) ∈ tenCeilingPairs)) := by
  rw [fiveSharedRemainder]
  constructor
  · rintro h ⟨K,f,ho,pref,_,h'⟩
    apply h
    rcases h' with hi|⟨hi,_⟩ <;> exact ⟨K,f,ho,pref,by omega⟩
  · rintro h ⟨K,f,ho,pref,lo⟩
    apply h
    refine ⟨K,f,ho,pref,capacityBounds K ho pref lo,?_⟩
    by_cases eq : (paired f).card = 5
    · exact .inr ⟨eq,fiveWithinTenTable K ho pref eq⟩
    · exact .inl (by omega)
end Cached8101
#print axioms Cached8101.fiveWithinTenTable
#print axioms Cached8101.remainingAfterTenCeiling
#print axioms Cached8101.tenCoreOrderedCount
