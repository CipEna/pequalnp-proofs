import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101SixCoreFloor
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP611Conflict
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP621Conflict
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP700Conflict
import PEqualNP.Research.L_meta_8101.L_meta_8101_CP710Conflict
import PEqualNP.Research.L_meta_8101.L_meta_8101_SixWidePurity
namespace Cached8101
open SixCore (core)
attribute [local irreducible] core paired

/-- Constraints when the smaller core has exactly seven points. -/
theorem sevenBoundary (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (small : (core K.A K.B (!c)).card = 7) :
    ((paired f).card = 6 → 9 ≤ (core K.A K.B c).card ∧ (core K.A K.B c).card ≤ 11) ∧
    ((paired f).card = 7 → 9 ≤ (core K.A K.B c).card ∧ (core K.A K.B c).card ≤ 12) := by
  have ge := allAtLeastSix K ho pref
  have caps := capacityBounds K ho pref (show 5 ≤ (paired f).card by omega) c
  obtain ⟨lower,_,upper,_,_⟩ := caps
  constructor
  · intro six
    have a := sixNeedsSeven K ho pref six c
    have b : (core K.A K.B c).card ≠ 7 := fun e => CP611Trace.impossible K ho pref six (c := c) e small
    have d : (core K.A K.B c).card ≠ 8 := fun e => CP621Trace.impossible K ho pref six (c := c) e small
    have z : (core K.A K.B c).card ≠ 12 := fun e => Restricted.sixSharedTwelveSeven K ho pref six (c := c) e small
    omega
  · intro seven
    have b : (core K.A K.B c).card ≠ 7 := fun e => CP700Trace.impossible K ho pref seven (c := c) e small
    have d : (core K.A K.B c).card ≠ 8 := fun e => CP710Trace.impossible K ho pref seven (c := c) e small
    omega

def SevenBoundary (K : Candidate) (k : Nat) := ∀ c, (core K.A K.B (!c)).card = 7 →
    ((k = 6 → 9 ≤ (core K.A K.B c).card ∧ (core K.A K.B c).card ≤ 11) ∧
     (k = 7 → 9 ≤ (core K.A K.B c).card ∧ (core K.A K.B c).card ≤ 12))

theorem sevenBoundaryRemainder : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20) (S : Finset V),
    (∀ v, Owns K.A K.B v (f v)) ∧ PrefersSingles K.A K.B f ∧ OptimalOwnerGeometry K f S ∧ CapacityBounds K (paired f).card ∧
    6 ≤ (paired f).card ∧ ((paired f).card = 6 → ∀ c, 7 ≤ (core K.A K.B c).card) ∧ TightCapacity K f S ∧
    (∀ c, (Matching.sideSet S c).card + (paired f).card ≤ (Matching.sideSet (Matching.leaves K S) c).card + (Matching.sideSet S (!c)).card) ∧
    SevenBoundary K (paired f).card := by
  constructor
  · rintro target ⟨K,_⟩
    exact target 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none
    apply sixCoreFloorRemainder.mpr
    rintro ⟨K,f,S,ho,pref,geo,cap,lo,c6,tight,leaves⟩
    exact none ⟨K,f,S,ho,pref,geo,cap,lo,c6,tight,leaves,fun _ small => sevenBoundary K ho pref small⟩
end Cached8101
#print axioms Cached8101.sevenBoundary
#print axioms Cached8101.sevenBoundaryRemainder

