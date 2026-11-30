import PEqualNP.Research.L_meta_8101.L_meta_8101_EightTenExclusion
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near tagged

theorem wideOneTag (K : Candidate) {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v))
    (c s) (wide : 4 ≤ (sector K c s).card) : (tagged f c ∩ Split.clients K f c s).card ≤ 1 := by
  classical
  by_contra! two
  have sub : tagged f c ∩ Split.clients K f c s ⊆ localizedTags K f c s := fun p hp =>
    taggedClientLocalization K ho (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hp).2
  have bound := twoTagsBoundSector K ho ((show 2 ≤ (tagged f c ∩ Split.clients K f c s).card by omega).trans (Finset.card_le_card sub))
  omega

theorem routedMember (K : Candidate) {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {c p} (pd : p ∈ core K.A K.B c) :
    ∃ s ∈ pencilDestinations K f c, p ∈ Split.clients K f c s := by
  have cover := Split.routedCover K (f := f) ho pref c
  exact Finset.mem_biUnion.mp (cover pd)

theorem routedTaggedCover (K : Candidate) {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) (c) (A : Finset (OperandId 20)) (inc : pencilDestinations K f c ⊆ A) :
    tagged f c ⊆ A.biUnion (fun s => tagged f c ∩ Split.clients K f c s) := by
  intro p pt
  have pc : p ∈ core K.A K.B c := taggedInCore ho pref c pt
  obtain ⟨s,sf,cl⟩ := routedMember K ho pref pc
  exact Finset.mem_biUnion.mpr ⟨s,inc sf,Finset.mem_inter.mpr ⟨pt,cl⟩⟩

theorem pureCovers (K : Candidate) {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v)) (c) :
    core K.A K.B c ⊆ (pureSigns K f c).biUnion (sector K c) := by
  have found (p) (pd : p ∈ core K.A K.B c) : ∃ s ∈ pureSigns K f c, p ∈ sector K c s := by
    obtain ⟨s,sq,_,hit⟩ := corePureSign K ho (c := c) (p := p) pd
    exact ⟨s,sq,hit⟩
  exact coverByMembership (T := core K.A K.B c) (U := pureSigns K f c) (L := sector K c) found

theorem singleFreeFull (K : Candidate) {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v)) (c)
    (one : (freeFor K f c).card ≤ 1) {s} (sf : s ∈ freeFor K f c) : core K.A K.B c ⊆ sector K c s := by
  intro p pd
  obtain ⟨j,_,jf,jh⟩ := corePureSign K ho (c := c) (p := p) pd
  exact Finset.card_le_one.mp one j jf s sf ▸ jh

theorem sectorFiveOfTwo (K : Candidate) (f : V → OperandId 20) (c s)
    (two : 2 ≤ (Split.clients K f c s).card) : (sector K c s).card ≤ 5 := by
  rcases Split.twoClientShape K f c s two with few|⟨y,_,pen⟩
  · omega
  · exact (Finset.card_le_card pen).trans_eq (nearFive y)

set_option maxHeartbeats 240000 in
theorem sixSharedNineSix (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (six : (paired f).card = 6)
    {c} (big : (core K.A K.B c).card = 9) (small : (core K.A K.B (!c)).card = 6) : False := by
  classical
  let F := freeFor K f c
  let Q := pureSigns K f c
  let T := tagged f c
  let L := Split.clients K f c
  let D := core K.A K.B c
  let S := sector K c
  let n (s) := (L s).card
  let m (s) := (T ∩ L s).card
  let B := F.filter fun s => 4 ≤ (S s).card
  have smallTags : core K.A K.B (!c) = tagged f (!c) := (Finset.eq_of_subset_of_card_le (taggedInCore ho pref (!c))
    (by rw [small,taggedCount ho (!c),six])).symm
  have holes : (unusedSigns f).card + 2 = (paired f).card := sharedUnusedCount ho
  have sp : (pureSigns K f (!c)).Nonempty := by
    obtain ⟨p,pd⟩ := Finset.card_pos.mp (show 0 < (core K.A K.B (!c)).card by omega)
    obtain ⟨s,hs,_⟩ := corePureSign K ho pd
    exact ⟨s,hs⟩
  have partition := freePartition K f c
  have pos := Finset.card_pos.mpr sp
  have fw : F.card ≤ 3 := by dsimp only [F]; omega
  have unused : unpairedCoreSigns K f c = ∅ := by simp [unpairedCoreSigns,smallTags]
  have inc : pencilDestinations K f c ⊆ F := by
    intro s hs
    simpa only [unused,Finset.union_empty] using (show s ∈ freeFor K f c ∪ unpairedCoreSigns K f c from (by unfold pencilDestinations at hs; exact (Finset.mem_filter.mp hs).1))
  have load := (liftedDemand K (f := f) ho pref c inc).1
  change D.card ≤ ∑ s ∈ F, n s at load
  have cap (s) (_ : s ∈ F) : n s ≤ 3 := Split.clientsCapacity K ho c s
  have bound := incidenceCap F n 3 cap
  have size : D.card = 9 := big
  have three (s) (sf : s ∈ F) : 3 ≤ n s := by
    have z := individualFloor cap (n := n) (by omega : 9 ≤ ∑ s ∈ F, n s) sf
    omega
  have unique (p) (pd : p ∈ D) : (Split.lanes K f c p).card ≤ 1 := by
    apply Split.uniqueOfNoSurplus K ho pref _ pd
    have b := Finset.sum_le_sum_of_subset_of_nonneg inc (f := n) (fun _ _ _ => Nat.zero_le _)
    change (∑ s ∈ pencilDestinations K f c, n s) ≤ D.card
    omega
  have oneOwner (p) (pd : p ∈ D) : (coreClients K f (!c) p).card ≤ 1 := by
    obtain ⟨s,sd,pc⟩ := routedMember K (f := f) ho pref (c := c) (p := p) pd
    have all := Split.allOnUniqueLane K ho pref (s := s) (p := p) (Split.memLanes.mpr ⟨sd,pc⟩) (unique p pd)
    apply (Finset.card_le_card all).trans (Split.targetsSmall K f c s p ?_)
    have sub : L s ⊆ S s := fun q qc => (Finset.mem_filter.mp qc).2.1
    have z := Finset.card_le_card sub
    have er := Finset.card_erase_add_one (sub pc)
    have si := three s (inc sd)
    change 3 ≤ (L s).card at si
    change 2 ≤ ((S s).erase p).card
    omega
  have tagCover := routedTaggedCover K ho pref c F inc
  have tcount := (Finset.card_le_card tagCover).trans Finset.card_biUnion_le
  change T.card ≤ ∑ s ∈ F, m s at tcount
  have tc : T.card = 6 := (taggedCount ho c).trans six
  have bs : B ⊆ F := Finset.filter_subset _ _
  have heavy := incidenceCap B m 1 (fun s sb => wideOneTag K ho c s (Finset.mem_filter.mp sb).2)
  have light := incidenceCap (F \ B) m 3 (fun s sb => (Finset.card_le_card Finset.inter_subset_right).trans (cap s (Finset.mem_sdiff.mp sb).1))
  have es := Finset.sum_sdiff bs (f := m)
  have ec := Finset.card_sdiff_add_card_eq_card bs
  have smallB : B.card ≤ 1 := by omega
  have qs : Q ⊆ F := pureSubsetFree
  have pc : D ⊆ Q.biUnion S := pureCovers K ho c
  let H := Q ∩ B
  have hq : H ⊆ Q := Finset.inter_subset_left
  have hc : H.card ≤ 1 := (Finset.card_le_card (show H ⊆ B from Finset.inter_subset_right)).trans smallB
  have lim (s) (sf : s ∈ F) : (S s).card ≤ 5 := sectorFiveOfTwo K f c s ((by decide : 2 ≤ 3).trans (three s sf))
  have wide := incidenceCap H (fun s => (S s).card) 5 (fun s hs => lim s (qs (hq hs)))
  have narrow := incidenceCap (Q \ H) (fun s => (S s).card) 3 (fun s sh => by
    obtain ⟨sq,no⟩ := Finset.mem_sdiff.mp sh
    by_contra! ge
    exact no (Finset.mem_inter.mpr ⟨sq,Finset.mem_filter.mpr ⟨qs sq,by omega⟩⟩))
  have totals := Finset.sum_sdiff hq (f := fun s => (S s).card)
  have rem := Finset.card_sdiff_add_card_eq_card hq
  have coverN := (Finset.card_le_card pc).trans Finset.card_biUnion_le
  have q3 : 3 ≤ Q.card := by omega
  let Z := freeFor K f (!c)
  let U := unpairedCoreSigns K f (!c)
  let lc := Split.clients K f (!c)
  have part := freePartition K f (!c)
  simp only [Bool.not_not] at part
  change Z.card + Q.card = _ at part
  have z1 : Z.card ≤ 1 := by omega
  have zg (s) (sz : s ∈ Z) : (lc s).card ≤ 1 := by
    have all := singleFreeFull K ho (!c) z1 sz
    have nine := (Finset.card_le_card all)
    have one := wideOneTag K ho (!c) s (by omega)
    have sub : lc s ⊆ tagged f (!c) := fun v vh => smallTags ▸ (Finset.mem_filter.mp vh).1
    rwa [Finset.inter_eq_right.mpr sub] at one
  have uc : U.card ≤ 3 := by
    have rem := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref c)
    change ((core K.A K.B (!(!c)) \ tagged f (!(!c))).image f).card ≤ 3
    rw [Bool.not_not]
    exact Finset.card_image_le.trans (by change (tagged f c).card = 6 at tc; omega)
  have ug (s) (su : s ∈ U) : (lc s).card ≤ 1 := by
    change s ∈ (core K.A K.B (!(!c)) \ tagged f (!(!c))).image f at su
    rw [Bool.not_not] at su
    obtain ⟨w,wu,rfl⟩ := Finset.mem_image.mp su
    have sub : lc (f w) ⊆ coreClients K f (!c) w := fun p pc =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp pc).1,(Finset.mem_inter.mp (Finset.mem_filter.mp pc).2.1).1⟩
    exact (Finset.card_le_card sub).trans (oneOwner w (Finset.mem_sdiff.mp wu).1)
  have rev := (liftedDemand K ho pref (!c) (show pencilDestinations K f (!c) ⊆ Z ∪ U from Finset.filter_subset _ _)).1
  rw [Finset.sum_union (freeOwnedDisjoint K f (!c))] at rev
  change (core K.A K.B (!c)).card ≤ (∑ s ∈ Z, (lc s).card) + ∑ s ∈ U, (lc s).card at rev
  have z := incidenceCap Z (fun s => (lc s).card) 1 zg
  have u := incidenceCap U (fun s => (lc s).card) 1 ug
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.sixSharedNineSix

