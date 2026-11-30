import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymSevenEightModel
import PEqualNP.Research.L_meta_8101.L_meta_8101_AsymPlane
import PEqualNP.Research.L_meta_8101.L_meta_8101_FivePencilDestinations

namespace Cached8101
open SixCore (core)

theorem noFiveSevenEight (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (c : Bool)
    (seven : (core K.A K.B c).card = 7) (eight : (core K.A K.B (!c)).card = 8) : False := by
  have sizes (d : Bool) : (core K.A K.B (FiveSquare.side c d)).card = Asym.size d := by
    cases d
    · exact seven
    · exact eight
  obtain ⟨sx⟩ := Asym.layoutFor K ho pref five c
  obtain ⟨ix⟩ := Asym.makeIndex K ho pref five c sizes
  obtain ⟨m,rules⟩ := Asym.rulesFromIndex K ho pref sx ix
  exact AsymSevenEight.noModel m rules

def AsymmetricFiveBounds (K : Candidate) : Prop :=
  (∀ c, 7 ≤ (core K.A K.B c).card) ∧ (∃ c, (core K.A K.B c).card ≤ 11) ∧
  (∀ c, (core K.A K.B c).card = 7 →
    9 ≤ (core K.A K.B (!c)).card ∧ (core K.A K.B (!c)).card ≤ 14) ∧
  ∀ c, (core K.A K.B c).card = 8 → (core K.A K.B (!c)).card ≤ 19

theorem asymmetricFiveBounds (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) : AsymmetricFiveBounds K := by
  obtain ⟨floor,any,low⟩ := fiveSharedAfterSevenSquare K ho pref five
  refine ⟨floor,low,?_,?_⟩
  · intro c seven
    refine ⟨?_,smallOppositePencilBound K ho pref five (!c) (k := 2) (by simpa using seven) (by decide) (by decide)⟩
    obtain ⟨d,large⟩ := any
    have ne : c ≠ d := fun eq => by rw [← eq,seven] at large; omega
    rw [boolOpposite ne] at large
    exact Nat.lt_of_le_of_ne large (fun e => noFiveSevenEight K ho pref five c seven e.symm)
  · intro c eight
    exact smallOppositePencilBound K ho pref five (!c) (k := 3) (by simpa using eight) (by decide) (by decide)

theorem remainingAfterAsymmetricBoundary : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20),
    (∀ v, Owns K.A K.B v (f v)) ∧ PrefersSingles K.A K.B f ∧
    (6 ≤ (paired f).card ∨ ((paired f).card = 5 ∧ AsymmetricFiveBounds K)) := by
  rw [fiveSharedRemainder]
  constructor
  · rintro none ⟨K,f,ho,pref,bounds⟩
    apply none
    refine ⟨K,f,ho,pref,?_⟩
    rcases bounds with lo|⟨five,_⟩ <;> omega
  · rintro none ⟨K,f,ho,pref,lo⟩
    apply none
    refine ⟨K,f,ho,pref,?_⟩
    by_cases five : (paired f).card = 5
    · exact .inr ⟨five,asymmetricFiveBounds K ho pref five⟩
    · exact .inl (by omega)

end Cached8101
#print axioms Cached8101.noFiveSevenEight
#print axioms Cached8101.asymmetricFiveBounds
#print axioms Cached8101.remainingAfterAsymmetricBoundary
