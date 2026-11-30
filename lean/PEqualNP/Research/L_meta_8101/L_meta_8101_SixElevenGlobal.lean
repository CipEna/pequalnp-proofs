import PEqualNP.Research.L_meta_8101.L_meta_8101_GlobalWideRoutes
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near tagged

/-- The exterior budgets exclude the eleven-by-seven boundary directly.
Two global wide owners cannot both repeat a route; if a two-member lane
is forced, it is the unique narrow lane and contains every wide owner. -/
theorem sixSharedElevenSeven (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (six : (paired f).card=6)
    {c} (big : (core K.A K.B c).card=11) (small : (core K.A K.B (!c)).card=7) : False := by
  classical
  let D := core K.A K.B c
  let R := activePool K f c
  let Z := freeFor K f (!c)
  let H := D.filter fun p => 5 ≤ (sector K (!c) (f p)).card
  let n (s) := (Split.clients K f c s).card
  let a (s) := (sector K c s).card
  let lane (p) := (Split.lanes K f c p).card
  have ip : pencilDestinations K f c ⊆ R := Finset.filter_subset _ _
  have ⟨one,_,three⟩ := sixWidePurity K ho pref six (c := c) (by omega) small
  have q3 := three (by omega)
  have uf : (unusedSigns f).card+2=(paired f).card := sharedUnusedCount ho
  have part := freePartition K f c
  have rev := freePartition K f (!c)
  simp only [Bool.not_not] at rev
  have z1 : Z.card ≤ 1 := by dsimp only [Z]; omega
  have extra : (unpairedCoreSigns K f c).card ≤ 1 := by
    have rem := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
    have tc := (taggedCount ho (!c)).trans six
    exact Finset.card_image_le.trans (by omega)
  have r4 : R.card ≤ 4 := (Finset.card_union_le _ _).trans (by omega)
  have cap (s) (_ : s ∈ R) : n s ≤ 3 := Split.clientsCapacity K ho c s
  have sum : D.card ≤ ∑ s ∈ R, n s := (liftedDemand K ho pref c ip).1
  have db : D.card=11 := big
  have ns (s) (sr : s ∈ R) : 2 ≤ n s := by
    have l := individualFloor cap sum sr; omega
  have a5 (s) (sr : s ∈ R) : a s ≤ 5 := sectorFiveOfTwo K f c s (ns s sr)
  have na (s) : n s ≤ a s := Finset.card_le_card (fun _ hs => (Finset.mem_filter.mp hs).2.1)
  have narrowTag : ∃ s ∈ R, a s ≤ 3 := by
    by_contra! all
    have cov := routedTaggedCover K ho pref c R ip
    have capT := Finset.card_biUnion_le_card_mul R (fun s => tagged f c ∩ Split.clients K f c s) 1
      (fun s sr => wideOneTag K ho c s (all s sr))
    have tags := (taggedCount ho c).trans six
    have le := (Finset.card_le_card cov).trans capT
    omega
  have pooled : (widePool K f (!c)).card ≤ 1 + H.card := by
    have inc : widePool K f (!c) ⊆ Z ∪ H.image f := by
      intro s sw
      obtain ⟨pool,wide⟩ := Finset.mem_filter.mp sw
      rcases Finset.mem_union.mp pool with zs|owned
      · exact Finset.mem_union_left _ zs
      · change s ∈ ((core K.A K.B (!(!c)) \ tagged f (!(!c))).image f) at owned
        rw [Bool.not_not] at owned
        obtain ⟨p,pd,eq⟩ := Finset.mem_image.mp owned
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp pd).1,eq ▸ wide⟩,eq⟩)
    have both := (Finset.card_le_card inc).trans (Finset.card_union_le Z (H.image f))
    have im : (H.image f).card ≤ H.card := Finset.card_image_le
    omega
  have budget := oppositeExteriorBudget K ho pref c
  have area : (R.biUnion (sector K c)).card ≤ ∑ s ∈ R, a s := Finset.card_biUnion_le
  change 21 ≤ (R.biUnion (sector K c)).card + _ at budget
  have hc : H ⊆ D := Finset.filter_subset _ _
  have laneTot : (∑ p ∈ D, lane p) ≤ ∑ s ∈ R, n s := by
    change (∑ p ∈ core K.A K.B c, (Split.lanes K f c p).card) ≤ _
    rw [Split.lanesCount]
    exact Finset.sum_le_sum_of_subset_of_nonneg ip (fun _ _ _ => Nat.zero_le _)
  by_cases narrow : ∃ s ∈ R, a s ≤ 2
  · obtain ⟨s,sr,as⟩ := narrow
    have an := na s
    have sc := oneDefect R n 3 cap sr
    have ac := oneDefect R a 5 a5 sr
    have unique (p) (pd : p ∈ D) : lane p ≤ 1 := by
      apply Split.uniqueOfNoSurplus K ho pref _ pd
      change (∑ s ∈ pencilDestinations K f c, n s) ≤ D.card
      have le := Finset.sum_le_sum_of_subset_of_nonneg ip (f := n) (fun _ _ _ => Nat.zero_le _)
      omega
    have allH : H ⊆ Split.clients K f c s := by
      intro p ph
      obtain ⟨pd,heavy⟩ := Finset.mem_filter.mp ph
      obtain ⟨t,td,pt⟩ := routedMember K (f := f) ho pref (c := c) (p := p) pd
      have thin := narrowSole K ho pref (Split.memLanes.mpr ⟨td,pt⟩) (unique p pd) (show 2 ≤ (sector K (!c) (f p)).card by omega)
      change a t ≤ 2 at thin
      by_cases eq : t = s
      · exact eq ▸ pt
      · have bad := twoDefects R n 3 cap sr (ip td) eq
        have nt := na t
        omega
    have hlim : H.card ≤ n s := Finset.card_le_card allH
    omega
  · obtain ⟨s,sr,as⟩ := narrowTag
    have ac := oneDefect R a 5 a5 sr
    have dup (p) (ph : p ∈ H) : 2 ≤ lane p := by
      obtain ⟨pd,heavy⟩ := Finset.mem_filter.mp ph
      by_contra! unique
      obtain ⟨t,td,pt⟩ := routedMember K (f := f) ho pref (c := c) (p := p) pd
      exact narrow ⟨t,ip td,narrowSole K ho pref (Split.memLanes.mpr ⟨td,pt⟩) (by change lane p ≤ 1; omega)
        (by omega)⟩
    have demand := extraLaneCharge D H lane hc (fun p pd => Split.lanesPos K ho pref pd) dup
    have upper := incidenceCap R n 3 cap
    omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.sixSharedElevenSeven

