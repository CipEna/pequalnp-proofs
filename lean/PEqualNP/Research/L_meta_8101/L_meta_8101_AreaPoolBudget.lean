import PEqualNP.Research.L_meta_8101.L_meta_8101_WholeShoreArea
namespace Cached8101.Restricted
open SixCore (core)
theorem productiveAreaBudget (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c : Bool) :
    (core K.A K.B c).card ≤ ((activePool K f c).card-1)*3 ∨
    24+4*(core K.A K.B c).card ≤ 15*(activePool K f c).card := by
  classical
  let R := activePool K f c
  let n (s) := (Split.clients K f c s).card
  let w (s) := (edgeWitness K c s).card
  let d (s) := (sector K c s).card
  have load : (core K.A K.B c).card ≤ ∑ s∈R,n s :=
    (liftedDemand K ho pref c (Finset.filter_subset _ _ : pencilDestinations K f c ⊆ R)).1
  by_cases empty : ∃ s∈R, n s=0
  · obtain ⟨s,sm,z⟩ := empty
    have := oneDefect R n 3 (fun t _ => Split.clientsCapacity K ho c t) sm
    exact .inl (by change _ ≤ (R.card-1)*3; omega)
  · push_neg at empty
    have cap (s) (sr : s∈R) : d s+w s+3*n s≤15 := by
      by_cases two : 2≤n s
      · have joint : d s+w s≤6 := twoClientJoint K f two
        have clients : n s≤3 := Split.clientsCapacity K ho c s
        omega
      · have pos : 0<n s := Nat.pos_of_ne_zero (empty s sr)
        have width : d s≤6 := activeSix K f c s pos
        have edge : w s≤6 := (Finset.card_le_card Finset.inter_subset_left).trans (oneRouteCenters K f pos)
        omega
    have sum := Finset.sum_le_sum cap
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,smul_eq_mul] at sum
    have edge : 21≤∑s∈R,w s := witnessBudget K ho pref c
    have area : (core K.A K.B c).card+3≤∑s∈R,d s := shoreAreaDemand K ho pref c
    exact .inr (by change _≤15*R.card; omega)
end Cached8101.Restricted
#print axioms Cached8101.Restricted.productiveAreaBudget
