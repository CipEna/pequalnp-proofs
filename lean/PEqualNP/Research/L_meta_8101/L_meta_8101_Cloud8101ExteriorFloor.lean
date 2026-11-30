import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101SevenBoundary
import PEqualNP.Research.L_meta_8101.L_meta_8101_MT631Conflict
import PEqualNP.Research.L_meta_8101.L_meta_8101_MT641Conflict
import PEqualNP.Research.L_meta_8101.L_meta_8101_SixElevenGlobal
import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenWideGlobal
namespace Cached8101
open SixCore (core)
attribute [local irreducible] core paired

theorem sixNeedsEight (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (six : (paired f).card=6)
    (c : Bool) : 8 ≤ (core K.A K.B c).card := by
  have lo := sixNeedsSeven K ho pref six c
  by_contra! small
  have eq : (core K.A K.B c).card = 7 := by omega
  have flip : (core K.A K.B (!(!c))).card = 7 := by simpa only [Bool.not_not] using eq
  have limits := (sevenBoundary K ho pref (c := !c) flip).1 six
  have n9 : (core K.A K.B (!c)).card ≠ 9 := fun h => MT631Trace.impossible K ho pref six h flip
  have n10 : (core K.A K.B (!c)).card ≠ 10 := fun h => MT641Trace.impossible K ho pref six h flip
  have n11 : (core K.A K.B (!c)).card ≠ 11 := fun h => Restricted.sixSharedElevenSeven K ho pref six h flip
  omega

theorem sevenNeedsNineOrTen (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (seven : (paired f).card=7)
    {c} (small : (core K.A K.B (!c)).card = 7) :
    (core K.A K.B c).card = 9 ∨ (core K.A K.B c).card = 10 := by
  have lo := (sevenBoundary K ho pref small).2 seven
  have hi : ¬ 11 ≤ (core K.A K.B c).card :=
    fun h => Restricted.sevenSharedLargeSeven K ho pref seven h small
  omega

def ExtentBounds (K : Candidate) (f : V → OperandId 20) := 
    (∀ c, 21 ≤ ((Restricted.activePool K f c).biUnion (sector K c)).card + (Restricted.widePool K f (!c)).card) ∧
    (let C := fun d => (Restricted.activePool K f d).biUnion (sector K d)
     42 ≤ (C false).card + (C true).card + (Restricted.widePool K f false ∪ Restricted.widePool K f true).card)

def ExteriorGeometry (K : Candidate) (f : V → OperandId 20) (S : Finset V) :=
    (∀ v, Owns K.A K.B v (f v)) ∧ PrefersSingles K.A K.B f ∧ OptimalOwnerGeometry K f S ∧ CapacityBounds K (paired f).card ∧
    6 ≤ (paired f).card ∧ ((paired f).card = 6 → ∀ c, 8 ≤ (core K.A K.B c).card) ∧
    ((paired f).card = 7 → ∀ c, (core K.A K.B (!c)).card = 7 → (core K.A K.B c).card = 9 ∨ (core K.A K.B c).card = 10) ∧
    TightCapacity K f S ∧ (∀ c, (Matching.sideSet S c).card + (paired f).card ≤ (Matching.sideSet (Matching.leaves K S) c).card + (Matching.sideSet S (!c)).card) ∧ ExtentBounds K f

theorem exteriorFloorRemainder : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20) (S : Finset V), ExteriorGeometry K f S := by
  constructor
  · rintro target ⟨K,_⟩
    exact target 20 K.A K.B rfl K.disjoint K.width K.unionWidth K.covers K.edges
  · intro none
    apply sevenBoundaryRemainder.mpr
    rintro ⟨K,f,S,ho,pref,geo,cap,lo,_,tight,leaves,_⟩
    exact none ⟨K,f,S,ho,pref,geo,cap,lo,sixNeedsEight K ho pref,fun h _ => sevenNeedsNineOrTen K ho pref h,
      tight,leaves,Restricted.oppositeExteriorBudget K ho pref,Restricted.jointExteriorBudget K ho pref⟩

set_option maxRecDepth 4096 in
theorem sixExteriorFloorCount : countPairs (fun a b => sizeTest 6 a b && sizeTest 6 b a && decide (8≤a ∧ 8≤b))=164 := by decide
end Cached8101
#print axioms Cached8101.sixNeedsEight
#print axioms Cached8101.sevenNeedsNineOrTen
#print axioms Cached8101.exteriorFloorRemainder

