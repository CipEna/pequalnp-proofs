import PEqualNP.Research.L_meta_8101.L_meta_8101_BalancedBottleneck
namespace Cached8101.Restricted
open SixCore (core coreMem)
attribute [local irreducible] core vertices near
theorem shoreAreaDemand (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c : Bool) :
    (core K.A K.B c).card+3 ≤ ∑ s∈activePool K f c,(sector K c s).card := by
  classical
  let D := core K.A K.B c
  let H := sameColor c
  let R := activePool K f c
  let B (p : V) := R.filter fun s => p ∈ sector K c s
  let cost (p : V) := (positions K.A K.B p).card-2
  have sub (p) (pm : p∈H) : (positions K.A K.B p).erase (f p) ⊆ B p := by
    intro s sh
    obtain ⟨ne,sp⟩ := Finset.mem_erase.mp sh
    have hit := mem_positions.mp sp
    exact Finset.mem_filter.mpr ⟨backupSignDestination K ho pref (mem_sameColor.mp pm) hit ne,Finset.mem_inter.mpr ⟨hit,pm⟩⟩
  have unit (p) (pm : p∈H) : cost p+(if p∈D then 1 else 0) ≤ (B p).card := by
    have bound := Finset.card_le_card (sub p pm)
    have er := Finset.card_erase_add_one (show f p∈positions K.A K.B p from mem_positions.mpr (ho p).1)
    dsimp only [cost]
    split
    · rename_i pd
      obtain ⟨j,jm,_,ps⟩ := corePureSign K ho pd
      have ne := memUnused.mp (Finset.mem_filter.mp jm).1 p
      have two := Finset.one_lt_card.mpr (show ∃ a∈positions K.A K.B p, ∃ b∈positions K.A K.B p, a≠b from
        ⟨f p,mem_positions.mpr (ho p).1,j,mem_positions.mpr (Finset.mem_inter.mp ps).1,ne⟩)
      omega
    · omega
  have row := Finset.sum_le_sum (s := H) unit
  rw [Finset.sum_add_distrib] at row
  have ds : D ⊆ H := fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have count : (∑ p∈H, if p∈D then 1 else 0)=D.card := by
    rw [←Finset.card_filter]
    exact congrArg Finset.card (Finset.ext (fun z => ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨ds h,h⟩⟩))
  rw [count] at row
  have cs := (candidateRestrictions K).costly c
  change 3≤∑ p∈H,cost p at cs
  have cols : (∑ p∈H,(B p).card) = ∑ s∈R,(H.filter fun p => p∈sector K c s).card := by
    simp only [B,Finset.card_filter]; exact Finset.sum_comm
  have eq (s) : (H.filter fun p => p∈sector K c s) = sector K c s :=
    Finset.ext (fun _ => ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp h).2,h⟩⟩)
  simp_rw [eq] at cols
  change D.card+3≤∑ s∈R, (sector K c s).card
  omega

theorem twoClientJoint (K : Candidate) (f : V → OperandId 20) {c s} (two : 2≤(Split.clients K f c s).card) :
    (sector K c s).card + (edgeWitness K c s).card ≤ 6 := by
  have cap : (edgeWitness K c s).card≤(doubleCenters (sector K c s)).card := Finset.card_le_card Finset.inter_subset_left
  rcases Split.twoClientShape K f c s two with small|⟨y,_,pencil⟩
  · have := twoRouteCenters K f two; omega
  · have one := Finset.card_le_card (pencilCenter pencil)
    rw [Finset.card_singleton] at one
    have five := (Finset.card_le_card pencil).trans_eq (nearFive y)
    omega

theorem sevenLabelsMaxNineteen (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (small : (activePool K f c).card≤7) : (core K.A K.B c).card≤19 := by
  classical
  by_contra! big
  let R := activePool K f c
  let n (s) := (Split.clients K f c s).card
  let w (s) := (edgeWitness K c s).card
  let a (s) := (sector K c s).card
  have load : (core K.A K.B c).card≤∑ s∈R,n s :=
    (liftedDemand K ho pref c (Finset.filter_subset _ _ : pencilDestinations K f c ⊆ R)).1
  change R.card≤7 at small
  have two (s) (sr : s∈R) : 2≤n s := by
    have b := oneDefect R n 3 (fun t _ => Split.clientsCapacity K ho c t) sr
    omega
  have cap : (∑ s∈R,(a s+w s))≤R.card*6 := incidenceCap R _ 6 (fun s sm => twoClientJoint K f (two s sm))
  rw [Finset.sum_add_distrib] at cap
  have edge : 21≤∑ s∈R,w s := witnessBudget K ho pref c
  have need : (core K.A K.B c).card+3≤∑ s∈R,a s := shoreAreaDemand K ho pref c
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.shoreAreaDemand
#print axioms Cached8101.Restricted.sevenLabelsMaxNineteen
