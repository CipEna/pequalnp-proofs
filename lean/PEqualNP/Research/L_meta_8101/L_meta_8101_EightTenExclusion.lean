import PEqualNP.Research.L_meta_8101.L_meta_8101_EightTenSupply
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near

theorem eightTenFalse (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c} (ten : (core K.A K.B c).card = 10) (eight : (core K.A K.B (!c)).card = 8) : False := by
  classical
  let F := freeFor K f c
  let U := unpairedCoreSigns K f c
  let P := pencilDestinations K f c
  let L := Split.clients K f c
  let n (s) := (L s).card
  let I (s) := (Split.incidences K f c s).card
  obtain ⟨om,only⟩ := eightOnlyOwned K ho pref five eight (by simp only [Bool.not_not,ten]; decide)
  obtain ⟨nh,need⟩ := fourExtraTargets K ho pref five om only eight
  simp only [Bool.not_not] at nh need
  have fw : F.card ≤ 2 := fiveFreeWidth K ho pref five c
  obtain ⟨uc,ub⟩ := eightOwnedBudget K ho pref five om eight
  have fb := freeAtMostThree K ho pref five om eight ten nh
  change U.card ≤ 3 at uc
  change (∑ s ∈ U, n s) ≤ 7 at ub
  change (∑ s ∈ F, n s) ≤ 3 at fb
  have inc : P ⊆ F ∪ U := Finset.filter_subset _ _
  have dis := freeOwnedDisjoint K f c
  obtain ⟨load,mass⟩ := liftedDemand K ho pref c inc
  rw [Finset.sum_union dis] at load mass
  change (core K.A K.B c).card ≤ (∑ s ∈ F, n s) + ∑ s ∈ U, n s at load
  rw [ten] at load
  change _ ≤ (∑ s ∈ F, I s) + ∑ s ∈ U, I s at mass
  have un : ∀ p ∈ core K.A K.B c, (Split.lanes K f c p).card ≤ 1 := by
    apply Split.uniqueOfNoSurplus K ho pref
    have bound := Finset.sum_le_sum_of_subset_of_nonneg inc (f := n) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_union dis] at bound
    change (∑ s ∈ P, n s) ≤ (∑ s ∈ F, n s) + ∑ s ∈ U, n s at bound
    change (∑ s ∈ P, n s) ≤ (core K.A K.B c).card
    rw [ten]; omega
  have zero (s) (inactive : n s = 0) : I s = 0 := by
    have empty : L s = ∅ := Finset.card_eq_zero.mp inactive
    change ((L s).sigma _).card = 0
    simp [empty]
  have fl (s) (sf : s ∈ F) : I s ≤ n s := by
    by_cases empty : n s = 0
    · rw [zero s empty]; omega
    by_cases wide : 3 ≤ (sector K c s).card
    · exact largeSectorTargets K f c s wide
    have small := Finset.card_le_card (show L s ⊆ sector K c s from fun p hp => (Finset.mem_filter.mp hp).2.1)
    change n s ≤ _ at small
    have es := Finset.card_erase_add_one sf
    have rest := Finset.sum_erase_add F n sf
    have active (t) (ht : t ∈ F.erase s) : 0 < n t := by
      have eq : F.erase s = {t} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        exact ⟨ht,fun j hj => Finset.card_le_one.mp (by omega : (F.erase s).card ≤ 1) j hj t ht⟩
      rw [eq,Finset.sum_singleton] at rest
      omega
    exact (wide (by have := freeSectorFloor K ho pref five ten sf active; omega)).elim
  have ul (s) (su : s ∈ U) : I s + 3*n s ≤ 12 := by
    by_cases empty : n s = 0
    · rw [zero s empty,empty]; decide
    obtain ⟨p,pc⟩ := Finset.card_pos.mp (show 0 < (L s).card by change 0 < n s; omega)
    obtain ⟨_,y,yc,_,loc⟩ := (show Split.routes K f c s p from (Finset.mem_filter.mp pc).2)
    have sp : s ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_union_right _ su,p,y,yc,fun q qs => by
      by_cases eq : q = p
      · exact Finset.mem_insert.mpr (.inl eq)
      · exact Finset.mem_insert_of_mem (loc (Finset.mem_erase.mpr ⟨eq,qs⟩))⟩
    exact Split.uniqueLabelBudget K ho pref om un (by omega) sp
  have fs := Finset.sum_le_sum fl
  have us := Finset.sum_le_sum ul
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,smul_eq_mul] at us
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.eightTenFalse

