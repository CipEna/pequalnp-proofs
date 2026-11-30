import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101SixEightExcluded
import PEqualNP.Research.L_meta_8101.L_meta_8101_SQ711Conflict
import PEqualNP.Research.L_meta_8101.L_meta_8101_DoubleNeighborBudget
import PEqualNP.Research.L_meta_8101.L_meta_8101_MatchedUniquePure
namespace Cached8101
open SixCore (core)
attribute [local irreducible] core paired

theorem eightNeedsNine (K : Candidate) (c : Bool) (a : (core K.A K.B c).card=8) :
    9 ≤ (core K.A K.B (!c)).card := by
  obtain ⟨f,ho,pref,_⟩ := (candidateRestrictions K).owners
  have lo := allAtLeastSix K ho pref
  have k := (capacityBounds K ho pref (show 5 ≤ (paired f).card by omega) c).1
  have bound := bothCoresAtLeastEight K ho pref (!c)
  by_contra! small
  have b : (core K.A K.B (!c)).card=8 := by omega
  have cs : (paired f).card=6 ∨ (paired f).card=7 ∨ (paired f).card=8 := by omega
  rcases cs with six|seven|eight
  · exact MT622Trace.impossible K ho pref six a b
  · exact SQ711Trace.impossible K ho pref seven a b
  · exact PB800Trace.impossible K ho pref eight a b

theorem witnessSizeBounds (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c : Bool) :
    let a := (core K.A K.B c).card
    let b := (core K.A K.B (!c)).card
    (b=8 → a≤12) ∧ (b=9 → a≤16) ∧
    (b=8 → 10≤a → (pureSigns K f (!c)).card=1) ∧
    (b=9 → 13≤a → (pureSigns K f (!c)).card=1) := by
  dsimp only
  have e := bothCoresAtLeastEight K ho pref (!c)
  obtain ⟨p,pd⟩ := Finset.card_pos.mp (show 0<(core K.A K.B (!c)).card by omega)
  obtain ⟨j,jm,_⟩ := corePureSign K ho pd
  have pos := Finset.card_pos.mpr (show (pureSigns K f (!c)).Nonempty from ⟨j,jm⟩)
  have width := Restricted.poolSizeBound K ho pref c
  have trade := Restricted.productivePoolBudget K ho pref c
  omega

def WitnessGeometry (K : Candidate) (f : V → OperandId 20) (S : Finset V) :=
  FloorGeometry K f S ∧ (∀ c, (core K.A K.B c).card=8 → 9 ≤ (core K.A K.B (!c)).card) ∧
  (∀ c, (core K.A K.B c).card ≤ ((Restricted.activePool K f c).card-1)*3 ∨
    42 + 3*(core K.A K.B c).card ≤ 15*(Restricted.activePool K f c).card) ∧
  (∀ c j, pureSigns K f c = {j} → (core K.A K.B c).card ≤ 10) ∧
  (∀ c, let a := (core K.A K.B c).card; let b := (core K.A K.B (!c)).card
    (b=8 → a≤12) ∧ (b=9 → a≤16) ∧ (b=8 → 10≤a → (pureSigns K f (!c)).card=1) ∧
    (b=9 → 13≤a → (pureSigns K f (!c)).card=1))

theorem witnessRemainder : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20) (S : Finset V), WitnessGeometry K f S := by
  constructor
  · rintro target ⟨K,_⟩
    exact target 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none
    apply sixEightSquareRemainder.mpr
    rintro ⟨K,f,S,g,_⟩
    have ho := g.1.1.1
    have pref := g.1.1.2.1
    have geo := g.1.1.2.2.1
    have lo := allAtLeastSix K ho pref
    exact none ⟨K,f,S,g,eightNeedsNine K,Restricted.productivePoolBudget K ho pref,
      fun _ _ one => Restricted.matchedUniquePureTen K ho pref geo.tight (by omega) one,witnessSizeBounds K ho pref⟩
end Cached8101
#print axioms Cached8101.SQ711Trace.impossible
#print axioms Cached8101.eightNeedsNine
#print axioms Cached8101.witnessRemainder
