import PEqualNP.Research.L_meta_8101.L_meta_8101_GlobalWideRoutes
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near tagged

/-- At least eleven core clients on at most four routes leave at most
two vertices whose owners contain five or more opposite vertices. -/
theorem fewGlobalWideOwners (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (big : 11 ≤ (core K.A K.B c).card) (width : (activePool K f c).card ≤ 4) :
    ((core K.A K.B c).filter fun p => 5 ≤ (sector K (!c) (f p)).card).card ≤ 2 := by
  classical
  let D := core K.A K.B c
  let R := activePool K f c
  let H := D.filter fun p => 5 ≤ (sector K (!c) (f p)).card
  let n (s) := (Split.clients K f c s).card
  let a (s) := (sector K c s).card
  let lane (p) := (Split.lanes K f c p).card
  change H.card ≤ 2
  change R.card ≤ 4 at width
  change 11 ≤ D.card at big
  have ip : pencilDestinations K f c ⊆ R := Finset.filter_subset _ _
  have cap (s) (_ : s ∈ R) : n s ≤ 3 := Split.clientsCapacity K ho c s
  have sum : D.card ≤ ∑ s ∈ R, n s := (liftedDemand K ho pref c ip).1
  have na (s) : n s ≤ a s := Finset.card_le_card (fun _ hs => (Finset.mem_filter.mp hs).2.1)
  by_cases narrow : ∃ s ∈ R, a s ≤ 2
  · obtain ⟨s,sr,as⟩ := narrow
    have an := na s
    have sc := oneDefect R n 3 cap sr
    have unique (p) (pd : p ∈ D) : lane p ≤ 1 := by
      apply Split.uniqueOfNoSurplus K ho pref _ pd
      change (∑ s ∈ pencilDestinations K f c, n s) ≤ D.card
      have le := Finset.sum_le_sum_of_subset_of_nonneg ip (f := n) (fun _ _ _ => Nat.zero_le _)
      omega
    have inc : H ⊆ Split.clients K f c s := by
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
    exact (Finset.card_le_card inc).trans (an.trans as)
  · have dup (p) (ph : p ∈ H) : 2 ≤ lane p := by
      obtain ⟨pd,heavy⟩ := Finset.mem_filter.mp ph
      by_contra! unique
      obtain ⟨t,td,pt⟩ := routedMember K (f := f) ho pref (c := c) (p := p) pd
      exact narrow ⟨t,ip td,narrowSole K ho pref (Split.memLanes.mpr ⟨td,pt⟩) (by change lane p ≤ 1; omega) (by omega)⟩
    have demand := extraLaneCharge D H lane (Finset.filter_subset _ _) (fun p pd => Split.lanesPos K ho pref pd) dup
    have upper := incidenceCap R n 3 cap
    have laneTot : (∑ p ∈ D, lane p) ≤ ∑ s ∈ R, n s := by
      change (∑ p ∈ core K.A K.B c, (Split.lanes K f c p).card) ≤ _
      rw [Split.lanesCount]
      exact Finset.sum_le_sum_of_subset_of_nonneg ip (fun _ _ _ => Nat.zero_le _)
    omega

theorem sevenSharedLargeSeven (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (seven : (paired f).card=7)
    {c} (big : 11 ≤ (core K.A K.B c).card) (small : (core K.A K.B (!c)).card=7) : False := by
  classical
  let D := core K.A K.B c
  let R := activePool K f c
  let Q := pureSigns K f c
  let Z := freeFor K f (!c)
  let H := D.filter fun p => 5 ≤ (sector K (!c) (f p)).card
  let n (s) := (Split.clients K f c s).card
  let a (s) := (sector K c s).card
  let m (s) := (tagged f c ∩ Split.clients K f c s).card
  have ip : pencilDestinations K f c ⊆ R := Finset.filter_subset _ _
  have uf : (unusedSigns f).card+2=(paired f).card := sharedUnusedCount ho
  have tc := (taggedCount ho (!c)).trans seven
  have eqSmall := (Finset.eq_of_subset_of_card_le (taggedInCore ho pref (!c)) (by omega)).symm
  have eqR : R = freeFor K f c := by simp only [R,activePool,unpairedCoreSigns,eqSmall,Finset.sdiff_self,Finset.image_empty,Finset.union_empty]
  have opposite : 0 < (pureSigns K f (!c)).card := by
    obtain ⟨p,pd⟩ := Finset.card_pos.mp (show 0 < (core K.A K.B (!c)).card by omega)
    obtain ⟨s,sp,_,_⟩ := corePureSign K ho pd
    exact Finset.card_pos.mpr ⟨s,sp⟩
  have part := freePartition K f c
  have r4 : R.card ≤ 4 := by rw [eqR]; omega
  have cap (s) (_ : s ∈ R) : n s ≤ 3 := Split.clientsCapacity K ho c s
  have sum : D.card ≤ ∑ s ∈ R, n s := (liftedDemand K ho pref c ip).1
  change 11 ≤ D.card at big
  have a5 (s) (sr : s ∈ R) : a s ≤ 5 := by
    have bound := individualFloor cap sum sr
    exact sectorFiveOfTwo K f c s (by change 2 ≤ n s; omega)
  have q3 : 3 ≤ Q.card := by
    have cov := Finset.card_le_card (pureCovers K ho c)
    change D.card ≤ (Q.biUnion (sector K c)).card at cov
    have up := Finset.card_biUnion_le_card_mul Q (sector K c) 5 (fun s hs => a5 s (eqR ▸ pureSubsetFree hs))
    omega
  have rev := freePartition K f (!c)
  simp only [Bool.not_not] at rev
  have z2 : Z.card ≤ 2 := by change Z.card+Q.card=_ at rev; omega
  have pooled : (widePool K f (!c)).card ≤ 4 := by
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
    have hh : H.card ≤ 2 := fewGlobalWideOwners K ho pref big r4
    omega
  have cov := routedTaggedCover K ho pref c R ip
  have load : 7 ≤ ∑ s ∈ R, m s := by
    rw [←seven,←taggedCount ho c]
    exact (Finset.card_le_card cov).trans Finset.card_biUnion_le
  have narrow (s) (sr : s ∈ R) (m2 : 2 ≤ m s) : a s ≤ 3 := by
    by_contra! large
    have lim : m s ≤ 1 := wideOneTag K ho c s large
    omega
  have someN : ∃ s ∈ R, 2 ≤ m s := by
    by_contra! none
    have up := incidenceCap R m 1 (fun s sr => Nat.le_of_lt_succ (none s sr))
    omega
  obtain ⟨s,sr,sm⟩ := someN
  have another : ∃ t ∈ R.erase s, 2 ≤ m t := by
    by_contra! none
    have z := incidenceCap (R.erase s) m 1 (fun t tr => Nat.le_of_lt_succ (none t tr))
    have e := Finset.sum_erase_add R m sr
    have sz := Finset.card_erase_add_one sr
    have ms : m s ≤ 3 := (Finset.card_le_card Finset.inter_subset_right).trans (Split.clientsCapacity K ho c s)
    omega
  obtain ⟨t,tr,tm⟩ := another
  obtain ⟨ts,rt⟩ := Finset.mem_erase.mp tr
  have area := twoDefects R a 5 a5 sr rt ts
  have as := narrow s sr sm
  have at' := narrow t rt tm
  have budget := oppositeExteriorBudget K ho pref c
  have area' : (R.biUnion (sector K c)).card ≤ ∑ s ∈ R, a s := Finset.card_biUnion_le
  change 21 ≤ (R.biUnion (sector K c)).card + _ at budget
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.sevenSharedLargeSeven

