import PEqualNP.Research.L_meta_8101.L_meta_8101_TagBackupDestinations
namespace Cached8101
open SixCore (core coreMem taggedInCore)

theorem coreInFree (K : Candidate) {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v)) (c : Bool) :
    core K.A K.B c ⊆ (freeFor K f c).biUnion (sector K c) := by
  have found (p) (hp : p ∈ core K.A K.B c) : ∃ i ∈ freeFor K f c, p ∈ sector K c i := by
    obtain ⟨i,_,hi,hit⟩ := corePureSign K ho (c := c) (p := p) hp
    exact ⟨i,hi,hit⟩
  exact coverByMembership (T := core K.A K.B c) (U := freeFor K f c) (L := sector K c) found

theorem fiveCoreSize (K : Candidate) {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5) (c : Bool) :
    5 ≤ (core K.A K.B c).card :=
  ((taggedCount ho c).trans five) ▸ Finset.card_le_card (taggedInCore ho pref c)

theorem freePartition (K : Candidate) (f : V → OperandId 20) (c : Bool) :
    (freeFor K f c).card + (pureSigns K f (!c)).card = (unusedSigns f).card :=
  Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)

theorem fiveFreeWidth (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (c : Bool) : (freeFor K f c).card ≤ 2 := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (core K.A K.B (!c)).card by have := fiveCoreSize K ho pref five (!c); omega)
  obtain ⟨i,hi,_,_⟩ := corePureSign K ho hp
  have pos := Finset.card_pos.mpr ⟨i,hi⟩
  have sum := freePartition K f c
  have count : (unusedSigns f).card + 2 = (paired f).card := sharedUnusedCount ho
  omega

/-- If only one unowned sign can serve this color, it contains the entire
core and localizes at most one of its five tags. -/
theorem loneFreeTagCapacity (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) {c} (one : (freeFor K f c).card ≤ 1) :
    ((freeFor K f c).biUnion (localizedTags K f c)).card ≤ 1 := by
  have large := fiveCoreSize K ho pref five c
  have each (s) (hs : s ∈ freeFor K f c) : (localizedTags K f c s).card ≤ 1 := by
    have sub : core K.A K.B c ⊆ sector K c s := by
      intro p hp
      obtain ⟨i,_,hi,hit⟩ := corePureSign K ho (c := c) (p := p) hp
      exact (Finset.card_le_one.mp one i hi s hs) ▸ hit
    by_contra! wide
    have cap := twoTagsBoundSector K ho (c := c) (i := s) wide
    have le := Finset.card_le_card sub
    omega
  have b := Finset.card_biUnion_le_card_mul _ _ 1 each
  simpa using b.trans (Nat.mul_le_mul_right 1 one)

theorem splitRequiresSeven (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) {c} (one : (freeFor K f c).card ≤ 1) :
    7 ≤ (core K.A K.B (!c)).card := by
  by_contra! low
  have unpaired := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
  have tags := (taggedCount ho (!c)).trans five
  have extra : (unpairedCoreSigns K f c).card ≤ 1 := Finset.card_image_le.trans (by omega)
  have backups := allTagBackups K ho pref c
  rw [Finset.union_biUnion] at backups
  have tally := (Finset.card_le_card backups).trans (Finset.card_union_le _ _)
  have free := loneFreeTagCapacity K ho pref five one
  have cap := Finset.card_biUnion_le_card_mul (unpairedCoreSigns K f c) (localizedTags K f c) 3
    (fun i _ => threeTagCapacity K ho c i)
  have ct := (taggedCount ho c).trans five
  omega

/-- A color with exactly the five tagged core vertices leaves only unowned
backup signs for the other color. To localize five distinct mates, both
available signs must contain at most three vertices of that color. -/
theorem fiveOnlyForcesSplit (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) {c} (opp : (core K.A K.B (!c)).card = 5) :
    (core K.A K.B c).card ≤ 6 ∧ 2 ≤ (pureSigns K f c).card := by
  classical
  let F := freeFor K f c
  let L := localizedTags K f c
  have opCount := (taggedCount ho (!c)).trans five
  have eq : tagged f (!c) = core K.A K.B (!c) :=
    Finset.eq_of_subset_of_card_le (taggedInCore ho pref (!c)) (by omega)
  have none : unpairedCoreSigns K f c = ∅ := by simp [unpairedCoreSigns,eq]
  have cover : tagged f c ⊆ F.biUnion L := by simpa [F,L,none] using allTagBackups K ho pref c
  have width : F.card ≤ 2 := fiveFreeWidth K ho pref five c
  have ct := (taggedCount ho c).trans five
  have small (i) (hi : i ∈ F) : (sector K c i).card ≤ 3 := by
    apply twoTagsBoundSector K ho (c := c) (i := i)
    by_contra! one
    have e := Finset.card_erase_add_one hi
    have others := Finset.card_biUnion_le_card_mul (F.erase i) L 3 (fun s _ => threeTagCapacity K ho c s)
    have all : F.biUnion L = L i ∪ (F.erase i).biUnion L := by
      conv_lhs => rw [← Finset.insert_erase hi,Finset.biUnion_insert]
    have b := Finset.card_le_card cover
    rw [all] at b
    have u := Finset.card_union_le (L i) ((F.erase i).biUnion L)
    change (L i).card < 2 at one
    omega
  have cap := (Finset.card_le_card (coreInFree K ho c)).trans
    (Finset.card_biUnion_le_card_mul F (sector K c) 3 small)
  refine ⟨by omega,?_⟩
  have sub : core K.A K.B c ⊆ (pureSigns K f c).biUnion (sector K c) := by
    have found (p) (hp : p ∈ core K.A K.B c) : ∃ i ∈ pureSigns K f c, p ∈ sector K c i := by
      obtain ⟨i,hi,_,hit⟩ := corePureSign K ho (c := c) (p := p) hp
      exact ⟨i,hi,hit⟩
    exact coverByMembership (T := core K.A K.B c) (U := pureSigns K f c) (L := sector K c) found
  have pcap := (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul _ _ 3
    (fun i hi => small i (pureSubsetFree (c := c) (K := K) (f := f) hi)))
  have floor := fiveCoreSize K ho pref five c
  omega

theorem fiveNeedsSix (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (d : Bool) : 6 ≤ (core K.A K.B d).card := by
  by_contra! low
  have exactFive : (core K.A K.B d).card = 5 := by have := fiveCoreSize K ho pref five d; omega
  obtain ⟨upper,many⟩ := fiveOnlyForcesSplit K ho pref five (c := !d) (by simpa using exactFive)
  have sum := freePartition K f d
  have total : (unusedSigns f).card + 2 = (paired f).card := sharedUnusedCount ho
  have cap := splitRequiresSeven K ho pref five (c := d) (by omega)
  omega

end Cached8101
#print axioms Cached8101.fiveNeedsSix
#print axioms Cached8101.splitRequiresSeven
