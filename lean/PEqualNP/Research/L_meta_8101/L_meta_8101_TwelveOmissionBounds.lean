import PEqualNP.Research.L_meta_8101.L_meta_8101_TwelveEightCleanRows
namespace Cached8101.Restricted
open SixCore (core coreMem)
attribute [local irreducible] core vertices near
theorem doubleOmitCap (K : Candidate) {d s} (two : 2 ≤ (sector K (!d) s).card) : (omissions K d s).card≤1 := by
  classical
  apply Finset.card_le_one.mpr
  intro q qh r rh
  by_contra diff
  have sub : sector K (!d) s ⊆ near q ∩ near r := fun z zm => Finset.mem_inter.mpr
    ⟨(Finset.mem_filter.mp qh).2.2.2 zm,(Finset.mem_filter.mp rh).2.2.2 zm⟩
  have := (Finset.card_le_card sub).trans (commonSmall _ _ diff)
  omega

theorem oneOmitPencil (K : Candidate) {f : V → OperandId 20} {d s}
    (su : s∈unusedSigns f) (mixed : s∉pureSigns K f d) (some : (omissions K d s).Nonempty) :
    ∃ y∈sector K (!d) s, omissions K d s ⊆ near y := by
  classical
  obtain ⟨q,qm⟩ := some
  obtain ⟨p,pm⟩ := (Finset.mem_filter.mp qm).2.1
  have opp : (sector K (!d) s).Nonempty := by
    by_contra h
    apply mixed
    refine Finset.mem_filter.mpr ⟨su,⟨p,(Finset.mem_inter.mp pm).1⟩,fun z zm => ?_⟩
    apply mem_sameColor.mpr
    by_contra off
    exact h ⟨z,Finset.mem_inter.mpr ⟨zm,mem_sameColor.mpr (boolOpposite (Ne.symm off))⟩⟩
  obtain ⟨y,ym⟩ := opp
  exact ⟨y,ym,fun r rm => near_mem.mpr (near_mem.mp ((Finset.mem_filter.mp rm).2.2.2 ym)).symm⟩

structure SmallFrame (K : Candidate) (f : V → OperandId 20) (c : Bool) where
  j : OperandId 20
  unique : pureSigns K f (!c)={j}
  big : core K.A K.B (!c) ⊆ vertices K.A K.B j
  dest : j ∈ freeFor K f (!c)

theorem smallFrame (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (a : (core K.A K.B c).card=12) (b : (core K.A K.B (!c)).card=8) :
    Nonempty (SmallFrame K f c) := by
  obtain ⟨p,pm⟩ := Finset.card_pos.mp (show 0<(core K.A K.B (!c)).card by omega)
  obtain ⟨j,jm,_⟩ := corePureSign K ho pm
  have nz := Finset.card_pos.mpr (show (pureSigns K f (!c)).Nonempty from ⟨j,jm⟩)
  have sz := poolSizeBound K ho pref c
  have w := productivePoolBudget K ho pref c
  obtain ⟨t,single⟩ := Finset.card_eq_one.mp (show (pureSigns K f (!c)).card=1 by omega)
  have tm : t∈pureSigns K f (!c) := single ▸ Finset.mem_singleton_self t
  have sub : core K.A K.B (!c) ⊆ sector K (!c) t := by simpa only [single,Finset.singleton_biUnion] using pureCovers K ho (!c)
  exact ⟨⟨t,single,sub.trans Finset.inter_subset_left,pureSubsetFree tm⟩⟩

noncomputable def secondary (K : Candidate) (f : V → OperandId 20) (c : Bool) (j) := (freeFor K f (!c)).erase j

theorem secondaryCount (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) {c} (fr : SmallFrame K f c) :
    (secondary K f c fr.j).card + (pureSigns K f c).card + 3 = (paired f).card := by
  have e := Finset.card_erase_add_one fr.dest
  have s := freePartition K f (!c)
  simp only [Bool.not_not] at s
  have h : (unusedSigns f).card+2=(paired f).card := sharedUnusedCount ho
  dsimp only [secondary]; omega

theorem secondaryOmissions (K : Candidate) {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v))
    {c} (fr : SmallFrame K f c) (tr : TwelveRouting K f c) (big : (core K.A K.B c).card=12) :
    (∀ s∈secondary K f c fr.j, s≠tr.idle → (omissions K (!c) s).card≤1) ∧
    (tr.idle∈secondary K f c fr.j → 3 ≤ (pureSigns K f c).card ∧ (omissions K (!c) tr.idle).card≤5) := by
  classical
  have mixed {s} (sm : s ∈ secondary K f c fr.j) : s∉pureSigns K f (!c) := fun m =>
    (Finset.mem_erase.mp sm).1 (Finset.mem_singleton.mp (fr.unique ▸ m))
  have free {s} (sm : s ∈ secondary K f c fr.j) : s∈unusedSigns f := (Finset.mem_sdiff.mp (Finset.mem_erase.mp sm).2).1
  constructor
  · intro s sm ne
    have pool : s∈activePool K f c := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨free sm,mixed sm⟩)
    have n := tr.others s pool ne
    have sub : Split.clients K f c s ⊆ sector K c s := fun p pm => (Finset.mem_filter.mp pm).2.1
    apply doubleOmitCap
    simp only [Bool.not_not]
    have := Finset.card_le_card sub
    omega
  · intro im
    have notP : tr.idle∉pureSigns K f c := by
      have wh := (Finset.mem_sdiff.mp (Finset.mem_erase.mp im).2).2
      simpa only [Bool.not_not] using wh
    have covers := Finset.card_le_card (pureCovers K ho c)
    have p5 := Finset.card_biUnion_le_card_mul (pureSigns K f c) (sector K c) 5 (fun t tm => by
      have pos := tr.others t (Finset.mem_union_left _ (pureSubsetFree tm)) (fun eq => notP (eq ▸ tm))
      exact sectorFiveOfTwo K f c t (by omega))
    refine ⟨by omega,?_⟩
    by_cases ne : (omissions K (!c) tr.idle).Nonempty
    · obtain ⟨y,_,sub⟩ := oneOmitPencil K (free im) (mixed im) ne
      exact (Finset.card_le_card sub).trans_eq (nearFive y)
    · exact (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp ne)).le.trans (by decide)

theorem cleanOutside (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c} (fr : SmallFrame K f c) :
    let E := core K.A K.B (!c) \ (secondary K f c fr.j).biUnion (omissions K (!c))
    (2≤(cleanRows K f (!c)).card → E.card≤3) ∧ (4≤(cleanRows K f (!c)).card → E.card≤1) := by
  apply cleanPencil ho
  intro p pm m mc eq q qm
  obtain ⟨qp,qh⟩ := Finset.mem_erase.mp qm
  obtain ⟨qd,no⟩ := Finset.mem_sdiff.mp qh
  exact (representedClean K ho pref pm mc eq fr.big qd qp).resolve_right no
end Cached8101.Restricted
#print axioms Cached8101.Restricted.secondaryOmissions
#print axioms Cached8101.Restricted.cleanOutside
