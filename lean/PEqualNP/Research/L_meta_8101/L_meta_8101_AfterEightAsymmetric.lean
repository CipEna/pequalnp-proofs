import PEqualNP.Research.L_meta_8101.L_meta_8101_AfterEqualEight
import PEqualNP.Research.L_meta_8101.L_meta_8101_EN9Plane
import PEqualNP.Research.L_meta_8101.L_meta_8101_EN9Conflict
import PEqualNP.Research.L_meta_8101.L_meta_8101_EightTenExclusion
namespace Cached8101
open SixCore (core)

theorem eightNineFalse (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c} (eight : (core K.A K.B c).card = 8) (nine : (core K.A K.B (!c)).card = 9) : False := by
  obtain ⟨m,valid,_⟩ := EN9.squareProducesModel K ho pref five c eight nine
  exact EN9Trace.noModel m valid

def finalNinePairs : List (Nat × Nat) := [(9,9),(9,10)]

theorem finalNineTable (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5) :
    CorePairTable finalNinePairs K := by
  intro c
  let a := (core K.A K.B c).card
  let b := (core K.A K.B (!c)).card
  have old := afterEqualEightTable K ho pref five c
  change (min a b,max a b) ∈ postEqualEightPairs at old
  simp only [postEqualEightPairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at old
  change (min a b,max a b) ∈ finalNinePairs
  simp only [finalNinePairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  by_contra bad
  rcases old with first|second|last|last
  · by_cases ord : a ≤ b
    · exact eightNineFalse K ho pref five (c := c) (by change a=8; omega) (by change b=9; omega)
    · exact eightNineFalse K ho pref five (c := !c) (by change b=8; omega) (by rw [Bool.not_not]; change a=9; omega)
  · by_cases ord : a ≤ b
    · exact Restricted.eightTenFalse K ho pref five (c := !c) (by change b=10; omega) (by rw [Bool.not_not]; change a=8; omega)
    · exact Restricted.eightTenFalse K ho pref five (c := c) (by change a=10; omega) (by change b=8; omega)
  · exact bad (.inl last)
  · exact bad (.inr last)

set_option maxRecDepth 4096 in
theorem finalNineCount : countPairs (fun a b => decide ((min a b,max a b) ∈ finalNinePairs)) = 3 := by decide

theorem afterEightAsymmetric : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20),
    (∀ v, Owns K.A K.B v (f v)) ∧ PrefersSingles K.A K.B f ∧ CapacityBounds K (paired f).card ∧
    (6 ≤ (paired f).card ∨ ((paired f).card = 5 ∧ FiveLayoutBounds K f ∧ EightCoreConditions K f ∧ CorePairTable finalNinePairs K)) := by
  rw [remainingAfterEqualEight]
  constructor
  · rintro h ⟨K,f,ho,pref,cap,br⟩
    apply h
    exact ⟨K,f,ho,pref,cap,br.imp_right (fun ⟨five,lay,geom,_⟩ => ⟨five,lay,geom,afterEqualEightTable K ho pref five⟩)⟩
  · rintro h ⟨K,f,ho,pref,cap,br⟩
    exact h ⟨K,f,ho,pref,cap,br.imp_right (fun ⟨five,lay,geom,_⟩ => ⟨five,lay,geom,finalNineTable K ho pref five⟩)⟩
end Cached8101
#print axioms Cached8101.eightNineFalse
#print axioms Cached8101.Restricted.eightTenFalse
#print axioms Cached8101.afterEightAsymmetric
#print axioms Cached8101.finalNineCount

