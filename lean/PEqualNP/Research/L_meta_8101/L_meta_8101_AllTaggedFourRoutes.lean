import PEqualNP.Research.L_meta_8101.L_meta_8101_BareExterior
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] vertices core tagged

/-- When both cores consist precisely of their paired vertices, three
available labels cannot serve a shore of at least eight shared owners. -/
theorem fourFreeOnPairedCore (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (all : ∀ c, core K.A K.B c = tagged f c) (eight : 8 ≤ (paired f).card) (c : Bool) :
    4 ≤ (freeFor K f c).card := by
  classical
  let F := freeFor K f c
  let L (s) := tagged f c ∩ Split.clients K f c s
  let n (s) := (L s).card
  have td := taggedCount ho c
  have cap (s) (_ : s ∈ F) : n s ≤ 3 :=
    (Finset.card_le_card (Finset.inter_subset_right : L s ⊆ Split.clients K f c s)).trans (Split.clientsCapacity K ho c s)
  have inc : pencilDestinations K f c ⊆ F := by
    have sub : pencilDestinations K f c ⊆ freeFor K f c ∪ unpairedCoreSigns K f c := Finset.filter_subset _ _
    simpa [unpairedCoreSigns,all,F] using sub
  have cover := routedTaggedCover K ho pref c F inc
  have sum : (paired f).card ≤ ∑ s ∈ F, n s := by
    rw [← td]
    exact (Finset.card_le_card cover).trans (Finset.card_biUnion_le)
  by_contra! small
  change F.card < 4 at small
  have total := incidenceCap F n 3 cap
  have few : (paired f).card ≤ 9 := by omega
  have narrow (s) (sf : s ∈ F) : (sector K c s).card ≤ 3 := by
    by_contra! wide
    have atMost := wideOneTag K ho c s wide
    change n s ≤ 1 at atMost
    have fl := individualFloor cap (n := n) sum sf
    omega
  have area := Finset.card_biUnion_le_card_mul F (sector K c) 3 narrow
  have ext := bareCoverage K ho pref all c
  change 21 ≤ (F.biUnion (sector K c)).card + _ at ext
  have unused : (unusedSigns f).card + 2 = (paired f).card := sharedUnusedCount ho
  omega

theorem eightPairedPureCap (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (all : ∀ c, core K.A K.B c = tagged f c) (eight : (paired f).card = 8) (c : Bool) :
    (pureSigns K f c).card ≤ 2 := by
  have bound := fourFreeOnPairedCore K ho pref all (by omega) (!c)
  have part := freePartition K f (!c)
  simp only [Bool.not_not] at part
  have unused : (unusedSigns f).card + 2 = (paired f).card := sharedUnusedCount ho
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.fourFreeOnPairedCore
#print axioms Cached8101.Restricted.eightPairedPureCap

