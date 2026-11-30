import PEqualNP.Research.L_meta_8101.L_meta_8101_UniqueHeavyCharge
import PEqualNP.Research.L_meta_8101.L_meta_8101_LabelTargetBudget
namespace Cached8101
open SixCore (core coreMem taggedInCore)

private theorem outsideSum {α : Type} [DecidableEq α] (P U : Finset α) :
    (∑ s ∈ P, if s ∈ U then 0 else 1) = (P \ U).card := by
  have eq : (P.filter fun s => s ∉ U) = P \ U := by ext s; simp
  rw [← eq, Finset.card_eq_sum_ones, Finset.sum_filter]
  simp

theorem fiveBothEleven (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (c : Bool) : (core K.A K.B c).card ≤ 11 := by
  classical
  by_contra! large
  have twelve : (core K.A K.B c).card = 12 := by have := Split.fiveAbsoluteTwelve K ho pref five c; omega
  obtain ⟨nine,_,sumBound⟩ := Split.twelveNeedsNine K ho pref five c large
  obtain ⟨j,hj⟩ := Split.singletonFreeOfTwelve K ho pref five (!c) (by simpa only [Bool.not_not] using twelve.ge)
  have om := Split.omissions K ho pref hj
  have tags := (taggedCount ho (!c)).trans five
  have pens := Split.corePencilsAtMostFour K ho pref (!c) om (by omega)
  have lo := Split.demandLower K ho pref (!c) 2 (fun _ hp =>
    (Split.nineHasTwoBackups K ho pref om (by omega) hp (by omega)).ge)
  simp only [Bool.not_not,five,nine] at lo
  let P := pencilDestinations K f c
  let U := unpairedCoreSigns K f c
  let I := Split.incidences K f c
  let L := Split.clients K f c
  let H := Split.heavy K f c
  let T := Split.tagClients K f c
  have charge := Split.heavyCharge K ho pref om pens (by omega)
  have width := Split.twelveDestinations K ho pref five c large
  have outside := Split.oneOutsideOwned K ho pref five c large
  change (P \ U).card ≤ 1 at outside
  change P.card + 4 ≤ _ at width
  have pen := outsideSum P U
  have b (s) (_ : s ∈ P) := Split.labelScore K ho pref om (by omega) nine.ge s
  have total := Finset.sum_le_sum b
  change (∑ s ∈ P, ((I s).card + (L s).card + 2*(T s).card)) ≤
    ∑ s ∈ P, (8 + 4*(if s ∈ U then 0 else 1) + (H s).card) at total
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,smul_eq_mul,pen] at total
  have mass := (Finset.card_le_card (Split.allTargetsRoute K ho pref c)).trans Finset.card_biUnion_le
  rw [Finset.card_sigma] at mass
  have tag := Split.tagIncidences K ho pref c
  change _ ≤ ∑ s ∈ P, (I s).card at mass
  change (paired f).card ≤ ∑ s ∈ P, (T s).card at tag
  change (∑ s ∈ P, (H s).card) + _ ≤ ∑ s ∈ P, (L s).card at charge
  omega

def boundedFivePairs := fivePairs.filter fun ab => ab.2 ≤ 11

theorem boundedFiveTable : boundedFivePairs =
  [(7,9),(7,10),(8,8),(8,9),(8,10),(8,11),(9,9),(9,10),(9,11),(10,10),(10,11),(11,11)] := by decide

theorem fiveWithinTable (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (c : Bool) :
    let a := (core K.A K.B c).card
    let b := (core K.A K.B (!c)).card
    (min a b,max a b) ∈ boundedFivePairs := by
  have tab := fivePairMembership K ho pref five c
  exact List.mem_filter.mpr ⟨tab,decide_eq_true (max_le (fiveBothEleven K ho pref five c) (fiveBothEleven K ho pref five (!c)))⟩

set_option maxRecDepth 4096 in
theorem boundedOrderedCount : countPairs (fun a b => fiveTest a b && decide (max a b ≤ 11)) = 20 := by decide

theorem remainingAfterElevenCeiling : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20),
    (∀ v, Owns K.A K.B v (f v)) ∧ PrefersSingles K.A K.B f ∧ CapacityBounds K (paired f).card ∧
    (6 ≤ (paired f).card ∨ ((paired f).card = 5 ∧ ∀ c,
      let a := (core K.A K.B c).card
      let b := (core K.A K.B (!c)).card
      (min a b,max a b) ∈ boundedFivePairs)) := by
  rw [fiveSharedRemainder]
  constructor
  · rintro h ⟨K,f,ho,pref,_,h'⟩
    apply h
    rcases h' with hi|⟨hi,_⟩ <;> exact ⟨K,f,ho,pref,by omega⟩
  · rintro h ⟨K,f,ho,pref,low⟩
    apply h
    refine ⟨K,f,ho,pref,capacityBounds K ho pref low,?_⟩
    by_cases eq : (paired f).card = 5
    · exact .inr ⟨eq,fiveWithinTable K ho pref eq⟩
    · exact .inl (by omega)
end Cached8101
#print axioms Cached8101.fiveBothEleven
#print axioms Cached8101.boundedOrderedCount
#print axioms Cached8101.remainingAfterElevenCeiling
