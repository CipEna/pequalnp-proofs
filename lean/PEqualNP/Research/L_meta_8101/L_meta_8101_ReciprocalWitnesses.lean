import PEqualNP.Research.L_meta_8101.L_meta_8101_AreaPoolBudget
namespace Cached8101.Restricted
open SixCore (core)
attribute [local irreducible] core vertices near
/-- Orient a complementary pair from a sign on the current shore to its opposite. -/
noncomputable def reciprocalPool (K : Candidate) (f : V → OperandId 20) (c : Bool) :=
  (activePool K f c).filter fun s => opp s ∈ activePool K f (!c)

theorem reciprocalFlip (K : Candidate) (f : V → OperandId 20) (c : Bool) :
    (reciprocalPool K f c).image opp = reciprocalPool K f (!c) := by
  classical
  ext s
  constructor
  · intro h
    obtain ⟨t,tm,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨left,right⟩ := Finset.mem_filter.mp tm
    exact Finset.mem_filter.mpr ⟨right,by simpa only [oppositeTwice,Bool.not_not] using left⟩
  · intro h
    obtain ⟨right,left⟩ := Finset.mem_filter.mp h
    exact Finset.mem_image.mpr ⟨opp s,Finset.mem_filter.mpr ⟨by simpa only [Bool.not_not] using left,
      by simpa only [oppositeTwice] using right⟩,oppositeTwice s⟩

theorem oneIfNotReciprocal (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c s} (outside : opp s ∉ activePool K f (!c)) : (edgeWitness K c s).card≤1 := by
  apply Finset.card_le_one.mpr
  intro p pm q qm
  obtain ⟨ph,pc⟩ := Finset.mem_inter.mp (Finset.mem_inter.mp pm).2
  obtain ⟨qh,qc⟩ := Finset.mem_inter.mp (Finset.mem_inter.mp qm).2
  have pcol := mem_sameColor.mp pc
  have qcol := mem_sameColor.mp qc
  have pe : opp s=f p := by
    by_contra ne
    exact outside (backupSignDestination K ho pref pcol ph ne)
  have qe : opp s=f q := by
    by_contra ne
    exact outside (backupSignDestination K ho pref qcol qh ne)
  exact sameOwnerInjective ho (pcol.trans qcol.symm) (pe.symm.trans qe)

theorem reciprocalCoverDemand (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c : Bool) :
    21+(reciprocalPool K f c).card ≤ (activePool K f c).card+
      ((reciprocalPool K f c).biUnion (edgeWitness K c)).card := by
  classical
  let R := activePool K f c
  let T := reciprocalPool K f c
  let W := edgeWitness K c
  have sub : T⊆R := Finset.filter_subset _ _
  have outside (s) (sm : s∈R\T) : (W s).card≤1 := by
    obtain ⟨sr,st⟩ := Finset.mem_sdiff.mp sm
    exact oneIfNotReciprocal K ho pref (fun h => st (Finset.mem_filter.mpr ⟨sr,h⟩))
  have small : ((R\T).biUnion W).card≤(R\T).card := by
    simpa only [Nat.mul_one] using Finset.card_biUnion_le_card_mul (R\T) W 1 outside
  have all : R.biUnion W ⊆ (R\T).biUnion W ∪ T.biUnion W := by
    intro p pm
    obtain ⟨s,sr,ps⟩ := Finset.mem_biUnion.mp pm
    by_cases st : s∈T
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s,st,ps⟩)
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s,Finset.mem_sdiff.mpr ⟨sr,st⟩,ps⟩)
  have total := (Finset.card_le_card ((witnessCover K ho pref c).trans all)).trans (Finset.card_union_le _ _)
  rw [(by decide : ∀ d, (sameColor d).card=21) (!c)] at total
  have parts := Finset.card_sdiff_add_card_eq_card sub
  change 21+T.card≤R.card+(T.biUnion W).card
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.reciprocalCoverDemand
