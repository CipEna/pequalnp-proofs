import PEqualNP.Research.L_meta_8101.L_meta_8101_EQ8Conflict
import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101Resume
namespace Cached8101
open SixCore (core)

theorem equalEightFalse (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c} (a : (core K.A K.B c).card = 8) (b : (core K.A K.B (!c)).card = 8) : False := by
  obtain ⟨m,valid,_⟩ := EQ8.squareProducesModel K ho pref five c a b
  exact EQ8Trace.noModel m valid

def postEqualEightPairs : List (Nat × Nat) := [(8,9),(8,10),(9,9),(9,10)]
def CorePairTable (pairs : List (Nat × Nat)) (K : Candidate) := ∀ c,
  let a := (core K.A K.B c).card
  let b := (core K.A K.B (!c)).card
  (min a b,max a b) ∈ pairs

theorem afterEqualEightTable (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5) :
    CorePairTable postEqualEightPairs K := by
  intro c
  let a := (core K.A K.B c).card
  let b := (core K.A K.B (!c)).card
  have mem := fiveAfterSevenNine K ho pref five c
  change (min a b,max a b) ∈ postSevenNinePairs at mem
  rw [postSevenNineTable] at mem
  rcases List.mem_cons.mp mem with eq|other
  · have lo := congrArg Prod.fst eq
    have hi := congrArg Prod.snd eq
    change min a b = 8 at lo
    change max a b = 8 at hi
    exact (equalEightFalse K ho pref five (c := c) (by change a = 8; omega) (by change b = 8; omega)).elim
  · exact other

set_option maxRecDepth 4096 in
theorem postEqualEightOrderedCount : countPairs (fun a b => decide ((min a b,max a b) ∈ postEqualEightPairs)) = 7 := by decide

theorem remainingAfterEqualEight : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20),
    (∀ v, Owns K.A K.B v (f v)) ∧ PrefersSingles K.A K.B f ∧ CapacityBounds K (paired f).card ∧
    (6 ≤ (paired f).card ∨ ((paired f).card = 5 ∧ FiveLayoutBounds K f ∧ EightCoreConditions K f ∧ CorePairTable postEqualEightPairs K)) := by
  rw [remainingAfterEightCore]
  constructor
  · rintro h ⟨K,f,ho,pref,cap,br⟩
    exact h ⟨K,f,ho,pref,cap,br.imp_right fun ⟨five,lay,geo,_⟩ => ⟨five,lay,geo⟩⟩
  · rintro h ⟨K,f,ho,pref,cap,br⟩
    exact h ⟨K,f,ho,pref,cap,br.imp_right fun ⟨five,lay,geo⟩ => ⟨five,lay,geo,afterEqualEightTable K ho pref five⟩⟩
end Cached8101
#print axioms Cached8101.equalEightFalse
#print axioms Cached8101.remainingAfterEqualEight
#print axioms Cached8101.postEqualEightOrderedCount

