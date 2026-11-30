import PEqualNP.Research.L_meta_8101.L_meta_8101_OppositeExteriorBudget
namespace Cached8101.Restricted
open SixCore (core coreMem)
attribute [local irreducible] core vertices near activePool widePool

theorem isolatedOwner (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (p : V)
    (out : p ∉ (activePool K f (color p)).biUnion (sector K (color p))) :
    vertices K.A K.B (f p) = {p} := by
  apply pref p
  by_contra single
  have cp : p ∈ core K.A K.B (color p) := coreMem.mpr ⟨rfl,single⟩
  obtain ⟨s,_,free,hit⟩ := corePureSign K ho cp
  have inside : s ∈ activePool K f (color p) := by unfold activePool; exact Finset.mem_union_left _ free
  exact out (Finset.mem_biUnion.mpr ⟨s,inside,hit⟩)

/-- A wide sign that occurs in both shore pools still accounts for only
one bare vertex: complements of different singleton owners are distinct. -/
theorem jointExteriorBudget (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) :
    let C := fun d => (activePool K f d).biUnion (sector K d)
    42 ≤ (C false).card + (C true).card + (widePool K f false ∪ widePool K f true).card := by
  classical
  let C := fun d => (activePool K f d).biUnion (sector K d)
  let D := C false ∪ C true
  let B := (Finset.univ : Finset V) \ D
  let W := widePool K f false ∪ widePool K f true
  have bare (p) (bp : p ∈ B) : p ∉ C (color p) := by
    have no := (Finset.mem_sdiff.mp bp).2
    by_cases pc : color p = true
    · rw [pc]; exact fun h => no (Finset.mem_union_right _ h)
    · rw [Bool.eq_false_iff.mpr pc]; exact fun h => no (Finset.mem_union_left _ h)
  have sub : B.image (fun p => opp (f p)) ⊆ W := by
    intro t ht
    obtain ⟨p,pb,eq⟩ : ∃ p ∈ B, opp (f p)=t := Finset.mem_image.mp ht
    rw [←eq]
    have wp := soleComplement K ho pref (p := p) rfl (bare p pb)
    cases dc : color p <;> simp only [dc,Bool.not_false,Bool.not_true] at wp
    · exact Finset.mem_union_right _ wp
    · exact Finset.mem_union_left _ wp
  have inj : Set.InjOn (fun p => opp (f p)) (B : Set V) := by
    intro p pp q qq eq
    have pq : f p = f q := by simpa only [oppositeTwice] using congrArg opp eq
    have shape := isolatedOwner K ho pref q (bare q qq)
    exact Finset.mem_singleton.mp (shape ▸ pq ▸ (ho p).1)
  have bound : (B.image (fun p => opp (f p))).card ≤ W.card := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj] at bound
  have total : B.card + D.card = 42 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
  have upper : D.card ≤ (C false).card+(C true).card := Finset.card_union_le _ _
  change 42 ≤ (C false).card + (C true).card + W.card
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.jointExteriorBudget

