import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101MatchedPencils
import PEqualNP.Research.L_meta_8101.L_meta_8101_PurePoolArea
import PEqualNP.Research.L_meta_8101.L_meta_8101_HighSharedPurity
namespace Cached8101
open SixCore (core)
open Restricted (activePool)
def purityFloor (k a : Nat) : Nat :=
  if 21≤k then 4 else if 20≤k then 3 else if 11≤a ∨ (7≤k ∧ 10≤a) then 2 else 1

theorem purityFloorBound (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (c : Bool) :
    purityFloor (paired f).card (core K.A K.B c).card ≤ (pureSigns K f c).card := by
  have few := Restricted.densePurity K ho pref tight c
  have six := allAtLeastSix K ho pref
  have floor := bothCoresAtLeastEight K ho pref c
  obtain ⟨p,pm⟩ := Finset.card_pos.mp (show 0<(core K.A K.B c).card by omega)
  obtain ⟨j,jm,_⟩ := corePureSign K ho pm
  have pos := Finset.card_pos.mpr (show (pureSigns K f c).Nonempty from ⟨j,jm⟩)
  unfold purityFloor
  split
  · exact few.2 ‹_›
  split
  · exact few.1 ‹_›
  split
  · rename_i big
    by_contra! one
    obtain ⟨s,eq⟩ := Finset.card_eq_one.mp (show (pureSigns K f c).card=1 by omega)
    have ten := Restricted.matchedUniquePureTen K ho pref tight (by omega) eq
    rcases big with a|⟨seven,a⟩
    · omega
    · have := matchedUniqueNine K ho pref tight seven eq; omega
  · omega

def shoreTest (k a b : Nat) : Bool :=
  let r := b-purityFloor k b-2
  let p := k-2-purityFloor k b
  sizeTest k a b && decide (8≤a ∧ (b=8 → 9≤a ∧ a≤11) ∧ (b=9 → a≤15) ∧
    (r≤7 → a≤19) ∧ (a≤(r-1)*3 ∨ 42+3*a≤15*r) ∧
    (a≤(r-1)*3 ∨ 24+4*a≤15*r) ∧ (a≤(r-1)*3 ∨ 3*a≤10*p+3*r))
theorem matchedSizeFilter (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (c : Bool) :
    shoreTest (paired f).card (core K.A K.B c).card (core K.A K.B (!c)).card = true := by
  have six := allAtLeastSix K ho pref
  have cap := capacityBounds K ho pref (by omega) c
  have low := bothCoresAtLeastEight K ho pref c
  have basic := witnessSizeBounds K ho pref c
  have lim := Restricted.poolSizeBound K ho pref c
  have purity := purityFloorBound K ho pref tight (!c)
  have parts := freePartition K f c
  have sub := Finset.card_le_card (pureSubsetFree (K:=K) (f:=f) (c:=c))
  have holes : (unusedSigns f).card+2=(paired f).card := sharedUnusedCount ho
  have edge := Restricted.productivePoolBudget K ho pref c
  have area := Restricted.productiveAreaBudget K ho pref c
  have pureArea := Restricted.productivePureArea K ho pref c
  simp only [shoreTest,sizeTest,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨cap,low,?_,?_,?_,?_,?_,?_⟩
  · intro b
    have nine := eightNeedsNine K (!c) b
    simp only [Bool.not_not] at nine
    have ex := Restricted.noTwelveEight K ho pref six (c:=c)
    have mx := basic.1 b
    have ne : (core K.A K.B c).card≠12 := fun a => ex a b
    exact ⟨nine,by omega⟩
  · intro b
    have ex := Restricted.noSixteenNine K ho pref six (c:=c)
    have mx := basic.2.1 b
    have ne : (core K.A K.B c).card≠16 := fun a => ex a b
    omega
  · intro r
    exact Restricted.sevenLabelsMaxNineteen K ho pref (by omega)
  all_goals omega
end Cached8101
#print axioms Cached8101.matchedSizeFilter
