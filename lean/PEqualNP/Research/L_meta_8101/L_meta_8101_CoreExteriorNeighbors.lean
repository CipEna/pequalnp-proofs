import PEqualNP.Research.L_meta_8101.L_meta_8101_OwnerForest
namespace Cached8101
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices

theorem allTaggedDestination (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (all : ∀ c, core K.A K.B c = tagged f c) {p s} (ps : p ∈ vertices K.A K.B s) (other : s ≠ f p) :
    s ∈ unusedSigns f := by
  rcases Finset.mem_union.mp (backupSignDestination K ho pref (c := color p) rfl ps other) with free|un
  · exact (Finset.mem_sdiff.mp free).1
  · simpa [unpairedCoreSigns,all] using un

theorem ownedExteriorAtMostOne (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (all : ∀ c, core K.A K.B c = tagged f c) (c : Bool) (w : V) :
    (sector K c (f w) \ core K.A K.B c).card ≤ 1 := by
  classical
  by_cases inCore : w ∈ core K.A K.B (color w)
  · have taggedW := all (color w) ▸ inCore
    obtain ⟨z,zc,zf,sh⟩ := tagPartner ho taggedW
    have zt : z ∈ tagged f (color z) := Finset.mem_filter.mpr ⟨mem_sameColor.mpr rfl,zf ▸ (Finset.mem_filter.mp taggedW).2⟩
    have no {v} (vs : v ∈ sector K c (f w)) : v ∈ core K.A K.B c := by
      obtain ⟨hm,vc⟩ := Finset.mem_inter.mp vs
      rw [sh,Finset.mem_insert,Finset.mem_singleton] at hm
      rcases hm with rfl|rfl
      · exact mem_sameColor.mp vc ▸ inCore
      · exact mem_sameColor.mp vc ▸ taggedInCore ho pref (color v) zt
    have empty : sector K c (f w) \ core K.A K.B c = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (fun _ hv => no hv)
    rw [empty]; decide
  · have single : ∃ j, vertices K.A K.B j = {w} := by
      by_contra none
      exact inCore (coreMem.mpr ⟨rfl,none⟩)
    have sub : sector K c (f w) \ core K.A K.B c ⊆ {w} := fun _ hv =>
      pref w single ▸ (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv).1).1
    exact (Finset.card_le_card sub).trans_eq (Finset.card_singleton _)

/-- If all unused labels on the opposite color are closed inside that core,
each position can reach at most one exterior neighbor. -/
theorem exteriorNeighbors (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (all : ∀ c, core K.A K.B c = tagged f c) {c p} (pc : color p = c)
    (closed : ∀ s ∈ unusedSigns f, sector K (!c) s ⊆ core K.A K.B (!c)) :
    (near p \ core K.A K.B (!c)).card ≤ (positions K.A K.B p).card := by
  classical
  let X (s : OperandId 20) := sector K (!c) (opp s) \ core K.A K.B (!c)
  have cap (s) : (X s).card ≤ 1 := by
    by_cases un : opp s ∈ unusedSigns f
    · have empty : X s = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (closed _ un)
      rw [empty]; decide
    · obtain ⟨w,eq⟩ := not_forall.mp (fun no => un (memUnused.mpr no))
      have ws : f w = opp s := Classical.not_not.mp eq
      simpa only [X,← ws] using ownedExteriorAtMostOne K ho pref all (!c) w
  have sub : near p \ core K.A K.B (!c) ⊆ (positions K.A K.B p).biUnion X := by
    intro q qh
    obtain ⟨qp,out⟩ := Finset.mem_sdiff.mp qh
    obtain ⟨s,sp,qs⟩ := edgesBySigns K.edges qp
    have cd := colorsDiffer (near_mem.mp qp)
    have qc : color q = !c := pc ▸ boolOpposite cd
    exact Finset.mem_biUnion.mpr ⟨s,sp,Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨qs,mem_sameColor.mpr qc⟩,out⟩⟩
  have b := (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul _ X 1 (fun s _ => cap s))
  simpa only [Nat.mul_one] using b
end Cached8101
#print axioms Cached8101.exteriorNeighbors

