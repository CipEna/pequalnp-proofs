import PEqualNP.Research.L_meta_8101.L_meta_8101_SNPlane
import PEqualNP.Research.L_meta_8101.L_meta_8101_SNConflict
import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveSharedLayouts
namespace Cached8101
open SixCore (core coreMem taggedInCore)
theorem sevenNineFalse (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c} (seven : (core K.A K.B c).card = 7) (nine : (core K.A K.B (!c)).card = 9) : False := by
  obtain ⟨sx⟩ := SN.splitLayout K ho pref five c seven nine
  obtain ⟨ix⟩ := SN.makeIndex K ho pref five c (by intro d; cases d; exact seven; exact nine)
  obtain ⟨m,valid⟩ := SN.rulesFromIndex K ho pref sx ix
  exact SNTrace.noModel m valid

def postSevenNinePairs := tenCeilingPairs.filter fun ab => 8 ≤ ab.1
theorem postSevenNineTable : postSevenNinePairs = [(8,8),(8,9),(8,10),(9,9),(9,10)] := by decide

theorem fiveAfterSevenNine (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5) (c : Bool) :
    let a := (core K.A K.B c).card
    let b := (core K.A K.B (!c)).card
    (min a b,max a b) ∈ postSevenNinePairs := by
  let a := (core K.A K.B c).card
  let b := (core K.A K.B (!c)).card
  have m := fiveWithinTenTable K ho pref five c
  apply List.mem_filter.mpr
  refine ⟨m,decide_eq_true ?_⟩
  change 8 ≤ min a b
  change (min a b,max a b) ∈ tenCeilingPairs at m
  rw [tenCeilingTable] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
  rcases m with m|m|m|m|m|m <;> obtain ⟨lo,hi⟩ := m <;> try omega
  by_cases ab : a ≤ b
  · rw [min_eq_left ab] at lo
    rw [max_eq_right ab] at hi
    exact (sevenNineFalse K ho pref five (c := c) lo hi).elim
  · have ba : b ≤ a := by omega
    rw [min_eq_right ba] at lo
    rw [max_eq_left ba] at hi
    exact (sevenNineFalse K ho pref five (c := !c) lo (by simpa only [Bool.not_not] using hi)).elim

set_option maxRecDepth 4096 in
theorem postSevenNineOrderedCount : countPairs (fun a b => fiveTest a b && decide (max a b ≤ 11) && decide (min a b ≤ 9) && keepSeven (min a b,max a b) && decide (max a b ≤ 10) && decide (8 ≤ min a b)) = 8 := by decide

theorem remainingAfterSevenNine : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20),
    (∀ v, Owns K.A K.B v (f v)) ∧ PrefersSingles K.A K.B f ∧ CapacityBounds K (paired f).card ∧
    (6 ≤ (paired f).card ∨ ((paired f).card = 5 ∧ FiveLayoutBounds K f ∧ ∀ c,
      let a := (core K.A K.B c).card
      let b := (core K.A K.B (!c)).card
      (min a b,max a b) ∈ postSevenNinePairs)) := by
  rw [remainingAfterLayouts]
  constructor
  · rintro h ⟨K,f,ho,pref,cap,p⟩
    exact h ⟨K,f,ho,pref,cap,p.imp_right (fun ⟨five,lay,_⟩ => ⟨five,lay⟩)⟩
  · rintro h ⟨K,f,ho,pref,cap,p⟩
    exact h ⟨K,f,ho,pref,cap,p.imp_right (fun ⟨five,lay⟩ => ⟨five,lay,fiveAfterSevenNine K ho pref five⟩)⟩
end Cached8101
#print axioms Cached8101.remainingAfterSevenNine
#print axioms Cached8101.sevenNineFalse
#print axioms Cached8101.postSevenNineOrderedCount

