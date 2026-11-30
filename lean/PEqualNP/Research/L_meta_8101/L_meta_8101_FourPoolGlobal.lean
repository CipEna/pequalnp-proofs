import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenWideGlobal
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near tagged

theorem poolSizeBound (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c : Bool) :
    (activePool K f c).card + (pureSigns K f (!c)).card + 2 ≤ (core K.A K.B (!c)).card := by
  have base : (activePool K f c).card ≤ (freeFor K f c).card+(unpairedCoreSigns K f c).card := Finset.card_union_le _ _
  have reserve := freePartition K f c
  have holes : (unusedSigns f).card+2=(paired f).card := sharedUnusedCount ho
  have tags := taggedCount ho (!c)
  have rest := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
  have img : (unpairedCoreSigns K f c).card ≤ (core K.A K.B (!c) \ tagged f (!c)).card := Finset.card_image_le
  omega

/-- With eight core vertices on a shore and at least six shared operands,
three backup labels would cover too few of all 21 vertices. -/
theorem poolNeedsFour (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (six : 6 ≤ (paired f).card) {c} (eight : 8 ≤ (core K.A K.B c).card) : 4 ≤ (activePool K f c).card := by
  classical
  let D := core K.A K.B c
  let R := activePool K f c
  let n (s) := (Split.clients K f c s).card
  let a (s) := (sector K c s).card
  let m (s) := (tagged f c ∩ Split.clients K f c s).card
  by_contra! small
  change R.card < 4 at small
  change 8 ≤ D.card at eight
  have inc : pencilDestinations K f c ⊆ R := Finset.filter_subset _ _
  have load : D.card ≤ ∑ s ∈ R, n s := (liftedDemand K ho pref c inc).1
  have cap (s) (_ : s ∈ R) : n s ≤ 3 := Split.clientsCapacity K ho c s
  have total := incidenceCap R n 3 cap
  have width (s) (sr : s ∈ R) : a s ≤ 5 := by
    have l := individualFloor cap load sr
    exact sectorFiveOfTwo K f c s (by change 2≤n s; omega)
  have cover := routedTaggedCover K ho pref c R inc
  have tag : (paired f).card ≤ ∑ s ∈ R, m s := by
    rw [←taggedCount ho c]; exact (Finset.card_le_card cover).trans Finset.card_biUnion_le
  have someN : ∃ s ∈ R, 2 ≤ m s := by
    by_contra! none
    have t := incidenceCap R m 1 (fun s sr => Nat.le_of_lt_succ (none s sr)); omega
  obtain ⟨s,sr,ms⟩ := someN
  have thin : a s ≤ 3 := by
    by_contra! big
    have strict : m s ≤ 1 := wideOneTag K ho c s big
    omega
  have ac := oneDefect R a 5 width sr
  have rev := poolSizeBound K ho pref (!c)
  simp only [Bool.not_not] at rev
  change (activePool K f (!c)).card + _ + 2 ≤ D.card at rev
  have opp : (widePool K f (!c)).card ≤ (activePool K f (!c)).card := Finset.card_filter_le _ _
  have area : (R.biUnion (sector K c)).card ≤ ∑ s ∈ R, a s := Finset.card_biUnion_le
  have budget := oppositeExteriorBudget K ho pref c
  change 21 ≤ (R.biUnion (sector K c)).card + _ at budget
  omega

theorem poolPurityBound (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (six : 6 ≤ (paired f).card)
    (c : Bool) (other : 8 ≤ (core K.A K.B (!c)).card) :
    (pureSigns K f c).card + 6 ≤ (core K.A K.B c).card := by
  have four := poolNeedsFour K ho pref six other
  have width := poolSizeBound K ho pref (!c)
  simp only [Bool.not_not] at width
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.poolNeedsFour
#print axioms Cached8101.Restricted.poolPurityBound

