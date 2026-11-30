import PEqualNP.Research.L_meta_8101.L_meta_8101_MatchingInterior
namespace Cached8101.Matching
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices eligible
set_option maxHeartbeats 240000
noncomputable def tightExtras (K : Candidate) (f : V → OperandId 20) (S : Finset V) (c : Bool) :=
  extraOwners K f (!c) ∩ S

theorem allAlternatives (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c p}
    (pd : p ∈ core K.A K.B c) :
    (∃ s ∈ freeFor K f c, p ∈ Split.clients K f c s) ∨
      ∃ w ∈ extraOwners K f (!c), p ∈ Split.clients K f c (f w) := by
  classical
  have ex := Restricted.routedMember K (f := f) ho pref (c := c) (p := p) pd
  let s := ex.choose
  have here : s ∈ pencilDestinations K f c := ex.choose_spec.1
  have cl : p ∈ Split.clients K f c s := ex.choose_spec.2
  have sub : pencilDestinations K f c ⊆ freeFor K f c ∪ unpairedCoreSigns K f c := Finset.filter_subset _ _
  rcases Finset.mem_union.mp (sub here) with free|extra
  · exact .inl ⟨s,free,cl⟩
  · change s ∈ (extraOwners K f (!c)).image f at extra
    obtain ⟨w,ww,sw⟩ := Finset.mem_image.mp extra
    exact .inr ⟨w,ww,sw ▸ cl⟩

attribute [local irreducible] Split.clients pencilDestinations freeFor extraOwners
theorem tightRouteCapacity (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : TightSet K (paired f).card S) (c : Bool) :
    (core K.A K.B c).card + 3*(pureSigns K f (!c)).card + 6 + 2*(tightExtras K f S c).card ≤
      3*(core K.A K.B (!c)).card := by
  classical
  let F := freeFor K f c
  let W := extraOwners K f (!c)
  let I := tightExtras K f S c
  let O := W \ S
  let C := Split.clients K f c
  have sub : core K.A K.B c ⊆ (F.biUnion C ∪ O.biUnion (fun w => C (f w))) ∪ I.biUnion (fun w => C (f w)) := by
    intro p pd
    rcases allAlternatives K ho pref pd with ⟨s,sf,ps⟩|⟨w,ww,ps⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s,sf,ps⟩))
    · by_cases ws : w ∈ S
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w,Finset.mem_inter.mpr ⟨ww,ws⟩,ps⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w,Finset.mem_sdiff.mpr ⟨ww,ws⟩,ps⟩))
  have lim := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have split := Finset.card_union_le (F.biUnion C) (O.biUnion (fun w => C (f w)))
  have cf := Finset.card_biUnion_le_card_mul F C 3 (fun s _ => Split.clientsCapacity K ho c s)
  have co := Finset.card_biUnion_le_card_mul O (fun w => C (f w)) 3 (fun w _ => Split.clientsCapacity K ho c (f w))
  have ci := Finset.card_biUnion_le_card_mul I (fun w => C (f w)) 1 (fun w wi =>
    insideCapacity K ho pref tight (Finset.mem_inter.mp wi).1 (Finset.mem_inter.mp wi).2)
  have parts : O.card + I.card = W.card := Finset.card_sdiff_add_card_inter _ _
  have fparts : F.card + (pureSigns K f (!c)).card = (unusedSigns f).card := freePartition K f c
  have unused : (unusedSigns f).card + 2 = (paired f).card := sharedUnusedCount ho
  have opposite : W.card + (tagged f (!c)).card = (core K.A K.B (!c)).card := by
    dsimp only [W]; rw [extraOwners]; exact Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
  have tags := taggedCount ho (!c)
  change _ + 2*I.card ≤ _
  omega

/-- The portion of the core outside the internal non-leaves must find
all its destinations among unused labels or owners outside the tight set. -/
theorem externalRouteCapacity (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : TightSet K (paired f).card S) (c : Bool) :
    ((core K.A K.B c) \ (S \ leaves K S)).card ≤
      3*((freeFor K f c).card + (extraOwners K f (!c) \ S).card) := by
  classical
  let F := freeFor K f c
  let O := extraOwners K f (!c) \ S
  let C := Split.clients K f c
  let D := (core K.A K.B c) \ (S \ leaves K S)
  have sub : D ⊆ F.biUnion C ∪ O.biUnion (fun w => C (f w)) := by
    intro p hp
    obtain ⟨pd,out⟩ := Finset.mem_sdiff.mp hp
    rcases allAlternatives K ho pref pd with ⟨s,sf,ps⟩|⟨w,ww,ps⟩
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s,sf,ps⟩)
    · have ext : w ∉ S := fun ws => out (Finset.mem_sdiff.mpr (internalClient K ho pref tight ww ws ps))
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w,Finset.mem_sdiff.mpr ⟨ww,ext⟩,ps⟩)
  have lim := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have cf := Finset.card_biUnion_le_card_mul F C 3 (fun s _ => Split.clientsCapacity K ho c s)
  have co := Finset.card_biUnion_le_card_mul O (fun w => C (f w)) 3 (fun w _ => Split.clientsCapacity K ho c (f w))
  change D.card ≤ 3*(F.card+O.card)
  omega
end Cached8101.Matching
#print axioms Cached8101.Matching.tightRouteCapacity
#print axioms Cached8101.Matching.externalRouteCapacity

