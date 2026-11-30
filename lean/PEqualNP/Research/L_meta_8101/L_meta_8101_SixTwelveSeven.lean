import PEqualNP.Research.L_meta_8101.L_meta_8101_SixSharedNineEdge
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices

/-- If twelve clients fill four destinations, every destination has three
clients. Each client then has one lane and its opposite owner sector can
contain at most one core vertex. -/
theorem fullTwelve (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    {R : Finset (OperandId 20)} (inc : pencilDestinations K f c ⊆ R)
    (width : R.card ≤ 4) (size : (core K.A K.B c).card = 12) :
    (∀ s ∈ R, 3 ≤ (Split.clients K f c s).card) ∧
    (∀ p ∈ core K.A K.B c, (coreClients K f (!c) p).card ≤ 1) := by
  classical
  let L := Split.clients K f c
  let n (s) := (L s).card
  have load := (liftedDemand K ho pref c inc).1
  change (core K.A K.B c).card ≤ ∑ s ∈ R, n s at load
  have cap (s) (_ : s ∈ R) : n s ≤ 3 := Split.clientsCapacity K ho c s
  have bound := incidenceCap R n 3 cap
  have three (s) (sr : s ∈ R) : 3 ≤ n s := by
    have floor := individualFloor cap (n := n) (by omega : 12 ≤ ∑ s ∈ R, n s) sr
    omega
  refine ⟨three,?_⟩
  intro p pd
  have unique : (Split.lanes K f c p).card ≤ 1 := by
    apply Split.uniqueOfNoSurplus K ho pref _ pd
    have b := Finset.sum_le_sum_of_subset_of_nonneg inc (f := n) (fun _ _ _ => Nat.zero_le _)
    change (∑ s ∈ pencilDestinations K f c, n s) ≤ (core K.A K.B c).card
    omega
  obtain ⟨s,sd,pc⟩ := routedMember K (f := f) ho pref (c := c) (p := p) pd
  have all := Split.allOnUniqueLane K ho pref (s := s) (p := p) (Split.memLanes.mpr ⟨sd,pc⟩) unique
  apply (Finset.card_le_card all).trans (Split.targetsSmall K f c s p ?_)
  have sub : L s ⊆ sector K c s := fun q qc => (Finset.mem_filter.mp qc).2.1
  have z := Finset.card_le_card sub
  have er := Finset.card_erase_add_one (sub pc)
  have si := three s (inc sd)
  change 3 ≤ (L s).card at si
  omega

theorem sixSharedTwelveSeven (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (six : (paired f).card = 6)
    {c} (big : (core K.A K.B c).card = 12) (small : (core K.A K.B (!c)).card = 7) : False := by
  classical
  let F := freeFor K f c
  let W := unpairedCoreSigns K f c
  let Q := pureSigns K f c
  let R := F ∪ W
  have holes : (unusedSigns f).card+2 = (paired f).card := sharedUnusedCount ho
  obtain ⟨p,pd⟩ := Finset.card_pos.mp (show 0 < (core K.A K.B (!c)).card by omega)
  obtain ⟨j,jp,_,_⟩ := corePureSign K ho pd
  have pj := Finset.card_pos.mpr ⟨j,jp⟩
  have part := freePartition K f c
  have fw : F.card ≤ 3 := by change F.card + _ = _ at part; omega
  have extra : W.card ≤ 1 := by
    have rem := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
    have tc := (taggedCount ho (!c)).trans six
    exact Finset.card_image_le.trans (by omega)
  have inc : pencilDestinations K f c ⊆ R := Finset.filter_subset _ _
  have rlim := Finset.card_union_le F W
  obtain ⟨three,owner⟩ := fullTwelve K ho pref inc (by change (F ∪ W).card ≤ 4; omega) big
  have cover := pureCovers K ho c
  have cap : (Q.biUnion (sector K c)).card ≤ Q.card*5 := Finset.card_biUnion_le_card_mul Q _ 5
    (fun s sq => sectorFiveOfTwo K f c s ((by decide : 2≤3).trans (three s (Finset.mem_union_left _ (pureSubsetFree sq)))))
  have low := Finset.card_le_card cover
  change (core K.A K.B c).card ≤ (Q.biUnion (sector K c)).card at low
  have q3 : 3 ≤ Q.card := by omega
  let Z := freeFor K f (!c)
  let T := unpairedCoreSigns K f (!c)
  let lc := Split.clients K f (!c)
  have more := freePartition K f (!c)
  simp only [Bool.not_not] at more
  change Z.card + Q.card = _ at more
  have z1 : Z.card ≤ 1 := by omega
  have zg (s) (sz : s ∈ Z) : (lc s).card ≤ 0 := by
    by_contra! pos
    have all := singleFreeFull K ho (!c) z1 sz
    have huge := (Finset.card_le_card all).trans (activeSix K f (!c) s pos)
    omega
  have tc := (taggedCount ho c).trans six
  have tc6 : T.card ≤ 6 := by
    have diff := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref c)
    change ((core K.A K.B (!(!c)) \ tagged f (!(!c))).image f).card ≤ 6
    rw [Bool.not_not]
    exact Finset.card_image_le.trans (by omega)
  have tg (s) (st : s ∈ T) : (lc s).card ≤ 1 := by
    change s ∈ (core K.A K.B (!(!c)) \ tagged f (!(!c))).image f at st
    rw [Bool.not_not] at st
    obtain ⟨w,wu,rfl⟩ := Finset.mem_image.mp st
    have sub : lc (f w) ⊆ coreClients K f (!c) w := fun _ pc =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp pc).1,(Finset.mem_inter.mp (Finset.mem_filter.mp pc).2.1).1⟩
    exact (Finset.card_le_card sub).trans (owner w (Finset.mem_sdiff.mp wu).1)
  have rev := (liftedDemand K ho pref (!c) (show pencilDestinations K f (!c) ⊆ Z ∪ T from Finset.filter_subset _ _)).1
  rw [Finset.sum_union (freeOwnedDisjoint K f (!c))] at rev
  change (core K.A K.B (!c)).card ≤ (∑ s ∈ Z, (lc s).card) + ∑ s ∈ T, (lc s).card at rev
  have z := incidenceCap Z (fun s => (lc s).card) 0 zg
  have t := incidenceCap T (fun s => (lc s).card) 1 tg
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.sixSharedTwelveSeven

