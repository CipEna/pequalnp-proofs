import PEqualNP.Research.L_meta_8101.L_meta_8101_DoubleNeighborGeometry
namespace Cached8101.Restricted
open SixCore (core)
attribute [local irreducible] near core vertices paired
noncomputable def edgeWitness (K : Candidate) (c : Bool) (s : OperandId 20) :=
  doubleCenters (sector K c s) ∩ sector K (!c) (opp s)

theorem witnessCover (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c : Bool) :
    sameColor (!c) ⊆ (activePool K f c).biUnion (edgeWitness K c) := by
  classical
  intro p hp
  have pc := mem_sameColor.mp hp
  obtain ⟨i,pi,q,qp,r,rp,qr,qi,ri⟩ := edgeSpan K.disjoint K.width K.edges p
  have col {v} (vm : v ∈ near p) : color v = c := by
    have neq := colorsDiffer (near_mem.mp vm)
    simpa only [pc,Bool.not_not] using boolOpposite neq
  have qc := col qp
  have rc := col rp
  have qmem : q ∈ sector K c (opp i) ∩ near p := Finset.mem_inter.mpr
    ⟨Finset.mem_inter.mpr ⟨qi,mem_sameColor.mpr qc⟩,qp⟩
  have rmem : r ∈ sector K c (opp i) ∩ near p := Finset.mem_inter.mpr
    ⟨Finset.mem_inter.mpr ⟨ri,mem_sameColor.mpr rc⟩,rp⟩
  have diff : opp i ≠ f q := fun e => qr.symm ((ho q).2 r (e ▸ ri) (rc.trans qc.symm))
  refine Finset.mem_biUnion.mpr ⟨opp i,backupSignDestination K ho pref qc qi diff,Finset.mem_inter.mpr ⟨?_,?_⟩⟩
  · exact centerMem.mpr (Finset.one_lt_card.mpr ⟨q,qmem,r,rmem,qr⟩)
  · rw [oppositeTwice]
    exact Finset.mem_inter.mpr ⟨mem_positions.mp pi,hp⟩

theorem witnessBudget (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c : Bool) :
    21 ≤ ∑ s ∈ activePool K f c, (edgeWitness K c s).card := by
  have bound := (Finset.card_le_card (witnessCover K ho pref c)).trans Finset.card_biUnion_le
  rw [(by decide : ∀ d, (sameColor d).card=21) (!c)] at bound
  exact bound

theorem clientWitnessTrade (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) {c s} (pos : 0 < (Split.clients K f c s).card) :
    2*(edgeWitness K c s).card + 3*(Split.clients K f c s).card ≤ 15 := by
  have sub : (edgeWitness K c s).card ≤ (doubleCenters (sector K c s)).card :=
    Finset.card_le_card Finset.inter_subset_left
  by_cases many : 2 ≤ (Split.clients K f c s).card
  · have upper := twoRouteCenters K f many
    have n := Split.clientsCapacity K ho c s
    omega
  · have upper := oneRouteCenters K f pos
    omega

theorem productivePoolBudget (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c : Bool) :
    (core K.A K.B c).card ≤ ((activePool K f c).card-1)*3 ∨
    42 + 3*(core K.A K.B c).card ≤ 15*(activePool K f c).card := by
  classical
  let R := activePool K f c
  let n (s) := (Split.clients K f c s).card
  let w (s) := (edgeWitness K c s).card
  have load : (core K.A K.B c).card ≤ ∑ s ∈ R, n s :=
    (liftedDemand K ho pref c (Finset.filter_subset _ _ : pencilDestinations K f c ⊆ R)).1
  by_cases empty : ∃ s ∈ R, n s = 0
  · obtain ⟨s,sr,z⟩ := empty
    have le := oneDefect R n 3 (fun t _ => Split.clientsCapacity K ho c t) sr
    exact .inl (by change _ ≤ (R.card-1)*3; omega)
  · push_neg at empty
    have localB (s) (hs : s ∈ R) : 2*w s + 3*n s ≤ 15 :=
      clientWitnessTrade K ho (Nat.pos_of_ne_zero (empty s hs))
    have sum := Finset.sum_le_sum localB
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,smul_eq_mul] at sum
    have big : 21 ≤ ∑ s ∈ R, w s := witnessBudget K ho pref c
    exact .inr (by change _ ≤ 15*R.card; omega)
end Cached8101.Restricted
#print axioms Cached8101.Restricted.productivePoolBudget
