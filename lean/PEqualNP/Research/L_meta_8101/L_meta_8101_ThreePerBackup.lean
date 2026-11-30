import PEqualNP.Research.L_meta_8101.L_meta_8101_SinglePureResidual
namespace Cached8101.Split
open SixCore (core coreMem taggedInCore)

def routes (K : Candidate) (f : V → OperandId 20) (c : Bool) (s : OperandId 20) (p : V) : Prop :=
  p ∈ sector K c s ∧ ∃ y, color y = !c ∧ y ∈ vertices K.A K.B (f p) ∧ (sector K c s).erase p ⊆ near y
noncomputable def clients (K : Candidate) (f : V → OperandId 20) (c : Bool) (s : OperandId 20) :=
  @Finset.filter V (routes K f c s) (Classical.decPred _) (core K.A K.B c)

theorem clientsCapacity (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (c s) : (clients K f c s).card ≤ 3 := by
  classical
  let R := clients K f c s
  have info (p : R) : p.val ∈ core K.A K.B c ∧ routes K f c s p.val := Finset.mem_filter.mp p.property
  have colored : R ⊆ sameColor c := fun p hp => mem_sameColor.mpr (coreMem.mp (info ⟨p,hp⟩).1).1
  apply commonBackupCapacity K ho R colored
  intro p
  obtain ⟨y,yc,hit,others⟩ := (info p).2.2
  refine ⟨y,yc,hit,?_⟩
  intro q hq
  obtain ⟨qp,qr⟩ := Finset.mem_erase.mp hq
  exact others (Finset.mem_erase.mpr ⟨qp,(info ⟨q,qr⟩).2.1⟩)

theorem routedCover (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c : Bool) :
    core K.A K.B c ⊆ (pencilDestinations K f c).biUnion (clients K f c) := by
  classical
  have found (p : V) (hp : p ∈ core K.A K.B c) : ∃ s ∈ pencilDestinations K f c, p ∈ clients K f c s := by
    obtain ⟨y,hit,opp⟩ := otherOnOwned (c := c) (p := p) ho hp
    have yc := boolOpposite (Ne.symm opp)
    obtain ⟨s,hs,ps,sub⟩ := localizedOwnerDestination K ho pref (c := c) (p := p) (y := y) (coreMem.mp hp).1 yc hit
    exact ⟨s,hs,Finset.mem_filter.mpr ⟨hp,ps,y,yc,hit,sub⟩⟩
  exact coverByMembership (T := core K.A K.B c) (U := pencilDestinations K f c) (L := clients K f c) found

theorem totalCapacity (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c : Bool) :
    (core K.A K.B c).card ≤ 3 * (pencilDestinations K f c).card := by
  have h := (Finset.card_le_card (routedCover K ho pref c)).trans (Finset.card_biUnion_le_card_mul _ _ 3
    (fun s _ => clientsCapacity K ho c s))
  simpa [Nat.mul_comm] using h

/-- Accounting for the unused signs and the shared owners cancels the number
of shared owners. This inequality applies to every preferred assignment. -/
theorem allSharedCapacity (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c : Bool) :
    (core K.A K.B c).card + 3 * (pureSigns K f (!c)).card + 6 ≤ 3 * (core K.A K.B (!c)).card := by
  classical
  let F := freeFor K f c
  let U := unpairedCoreSigns K f c
  let P := pencilDestinations K f c
  have parts := freePartition K f c
  have all : (unusedSigns f).card + 2 = (paired f).card := sharedUnusedCount ho
  have tags := taggedCount ho (!c)
  have rem := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
  have extra : U.card ≤ (core K.A K.B (!c) \ tagged f (!c)).card := Finset.card_image_le
  have sub : P ⊆ F ∪ U := Finset.filter_subset _ _
  have lim := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have cap := totalCapacity K ho pref c
  change F.card + _ = _ at parts
  change _ ≤ 3 * P.card at cap
  omega

theorem twelveCapacity (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (c : Bool) (large : 12 ≤ (core K.A K.B c).card) :
    (core K.A K.B c).card + 12 ≤ 3 * (core K.A K.B (!c)).card := by
  classical
  let F := freeFor K f c
  let U := unpairedCoreSigns K f c
  let P := pencilDestinations K f c
  have fw : F.card ≤ 2 := fiveFreeWidth K ho pref five c
  obtain ⟨s,hs,no⟩ : ∃ s ∈ F, ¬inOnePencilWithException K c s := by
    by_contra! all
    have le := (Finset.card_le_card (coreInFree K ho c)).trans (pencilUnionSize K c F all)
    omega
  have ps : P ⊆ F.erase s ∪ U := by
    intro j hj
    obtain ⟨dst,shape⟩ := Finset.mem_filter.mp hj
    rcases Finset.mem_union.mp dst with jf|ju
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun e => no (e ▸ shape),jf⟩)
    · exact Finset.mem_union_right _ ju
  have er := Finset.card_erase_add_one hs
  have width := (Finset.card_le_card ps).trans (Finset.card_union_le _ _)
  have extra : U.card ≤ (core K.A K.B (!c) \ tagged f (!c)).card := Finset.card_image_le
  have tags := (taggedCount ho (!c)).trans five
  have rem := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
  have cap := totalCapacity K ho pref c
  change _ ≤ 3 * P.card at cap
  omega

end Cached8101.Split
#print axioms Cached8101.Split.clientsCapacity
#print axioms Cached8101.Split.allSharedCapacity
#print axioms Cached8101.Split.twelveCapacity
