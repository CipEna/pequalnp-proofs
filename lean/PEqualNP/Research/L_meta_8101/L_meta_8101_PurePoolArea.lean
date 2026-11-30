import PEqualNP.Research.L_meta_8101.L_meta_8101_ReciprocalWitnesses
namespace Cached8101.Restricted
open SixCore (core)
theorem productivePureArea (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c : Bool) :
    (core K.A K.B c).card ≤ ((activePool K f c).card-1)*3 ∨
    3*(core K.A K.B c).card ≤ 10*(pureSigns K f c).card+3*(activePool K f c).card := by
  classical
  let D := core K.A K.B c
  let R := activePool K f c
  let P := pureSigns K f c
  let n (s) := (Split.clients K f c s).card
  let w (s) := (sector K c s).card
  have pr : P⊆R := fun s sm => Finset.mem_union_left _ (pureSubsetFree sm)
  have demand : D.card≤∑s∈R,n s := (liftedDemand K ho pref c (Finset.filter_subset _ _ : pencilDestinations K f c ⊆ R)).1
  have cover : D.card≤∑s∈P,w s := (Finset.card_le_card (pureCovers K ho c)).trans Finset.card_biUnion_le
  have capacity (s) (_ : s∈R) : n s≤3 := Split.clientsCapacity K ho c s
  by_cases empty : ∃ s∈R, n s=0
  · obtain ⟨s,sm,z⟩ := empty
    have := oneDefect R n 3 capacity sm
    exact .inl (by change D.card≤(R.card-1)*3; omega)
  · push Not at empty
    have cap (s) (sm : s∈P) : 2*w s+n s≤13 := by
      have mx := capacity s (pr sm)
      by_cases two : 2≤n s
      · rcases Split.twoClientShape K f c s two with small|⟨y,_,sub⟩
        · change w s≤3 at small; omega
        · have five : w s≤5 := (Finset.card_le_card sub).trans_eq (nearFive y); omega
      · have six : w s≤6 := activeSix K f c s (Nat.pos_of_ne_zero (empty s (pr sm)))
        omega
    have sum := Finset.sum_le_sum cap
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,smul_eq_mul] at sum
    have ex := incidenceCap (R\P) n 3 (fun s sm => capacity s (Finset.mem_sdiff.mp sm).1)
    have all := Finset.sum_sdiff pr (f := n)
    have sizes := Finset.card_sdiff_add_card_eq_card pr
    exact .inr (by change 3*D.card ≤ 10*P.card+3*R.card; omega)
end Cached8101.Restricted
#print axioms Cached8101.Restricted.productivePureArea
