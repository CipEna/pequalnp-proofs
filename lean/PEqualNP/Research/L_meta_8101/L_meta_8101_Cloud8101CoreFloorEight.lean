import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101MatchedExterior
import PEqualNP.Research.L_meta_8101.L_meta_8101_MT730Conflict
namespace Cached8101
open SixCore (core)
attribute [local irreducible] core paired

theorem bothCoresAtLeastEight (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c : Bool) :
    8 ≤ (core K.A K.B c).card := by
  have lo := allAtLeastSix K ho pref
  have cap := (capacityBounds K ho pref (show 5 ≤ (paired f).card by omega) c).1
  by_contra! small
  have cases : (paired f).card=6 ∨ (paired f).card=7 := by omega
  rcases cases with six|seven
  · have := sixNeedsEight K ho pref six c
    omega
  · have eq : (core K.A K.B c).card=7 := by omega
    have flip : (core K.A K.B (!(!c))).card=7 := by simpa only [Bool.not_not] using eq
    have ten := sevenOppositeTen K ho pref seven (c := !c) flip
    exact MT730Trace.impossible K ho pref seven ten flip

theorem candidateCoresAtLeastEight (K : Candidate) (c : Bool) : 8 ≤ (core K.A K.B c).card := by
  obtain ⟨f,ho,pref,_⟩ := (candidateRestrictions K).owners
  exact bothCoresAtLeastEight K ho pref c

theorem coreFloorEightRemainder : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20) (S : Finset V),
    MatchedGeometry K f S ∧ (∀ c, 8 ≤ (core K.A K.B c).card) ∧
    (∀ c, 4 ≤ (Restricted.activePool K f c).card ∧ (pureSigns K f c).card + 6 ≤ (core K.A K.B c).card) := by
  constructor
  · rintro target ⟨K,_⟩
    exact target 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none
    apply matchedExteriorRemainder.mpr
    rintro ⟨K,f,S,g⟩
    have ho := g.1.1
    have pref := g.1.2.1
    have lo := allAtLeastSix K ho pref
    have eight := bothCoresAtLeastEight K ho pref
    exact none ⟨K,f,S,g,eight,fun c => ⟨Restricted.poolNeedsFour K ho pref lo (eight c),
      Restricted.poolPurityBound K ho pref lo c (eight (!c))⟩⟩

set_option maxRecDepth 4096 in
theorem sevenCoreFloorCount : countPairs (fun a b => sizeTest 7 a b && sizeTest 7 b a && decide (8≤a ∧ 8≤b))=172 := by decide

set_option maxRecDepth 4096 in
theorem eightSquareCount : countPairs (fun a b => sizeTest 8 a b && sizeTest 8 b a && decide (a ≠ 8 ∨ b ≠ 8))=177 := by decide
end Cached8101
#print axioms Cached8101.MT730Trace.impossible
#print axioms Cached8101.bothCoresAtLeastEight
#print axioms Cached8101.candidateCoresAtLeastEight
#print axioms Cached8101.coreFloorEightRemainder

