import PEqualNP.Research.L_meta_8101.L_meta_8101_CoreExteriorNeighbors
import PEqualNP.Research.L_meta_8101.L_meta_8101_SixSharedNineEdge
namespace Cached8101
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near unusedSigns freeFor

theorem taggedOwnerAtMostTwo (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (all : ∀ c, core K.A K.B c = tagged f c) (w : V) : (vertices K.A K.B (f w)).card ≤ 2 := by
  by_cases cw : w ∈ core K.A K.B (color w)
  · obtain ⟨z,_,_,shape⟩ := tagPartner ho (all (color w) ▸ cw)
    rw [shape]
    exact (Finset.card_insert_le _ _).trans (by simp)
  · have existsS : ∃ j, vertices K.A K.B j = {w} := by
      by_contra no
      exact cw (coreMem.mpr ⟨rfl,no⟩)
    rw [pref w existsS]; simp

/-- If the vertex lies on none of the unused signed operands, separating
its five incident edges forces the complement of its owner to be unused. -/
theorem bareComplement (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (all : ∀ c, core K.A K.B c = tagged f c) (p : V)
    (no : ∀ s ∈ unusedSigns f, p ∉ vertices K.A K.B s) :
    opp (f p) ∈ unusedSigns f ∧ near p ⊆ vertices K.A K.B (opp (f p)) := by
  classical
  have sub : near p ⊆ vertices K.A K.B (opp (f p)) := by
    intro q qp
    obtain ⟨s,sp,hq⟩ := edgesBySigns K.edges qp
    have hp := mem_positions.mp sp
    have eq : s = f p := by
      by_contra ns
      exact no s (allTaggedDestination K ho pref all hp ns) hp
    exact eq ▸ hq
  refine ⟨memUnused.mpr ?_,sub⟩
  intro v eq
  have cap := taggedOwnerAtMostTwo K ho pref all v
  rw [eq] at cap
  have le := Finset.card_le_card sub
  rw [nearFive] at le
  omega

/-- On either shore, every uncovered vertex needs its own unused
complement. This also counts vertices outside the induced core. -/
theorem bareCoverage (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (all : ∀ c, core K.A K.B c = tagged f c) (c : Bool) :
    21 ≤ ((freeFor K f c).biUnion (sector K c)).card + (unusedSigns f).card := by
  classical
  let F := freeFor K f c
  let U := F.biUnion (sector K c)
  let B := sameColor c \ U
  have between : (B.image (fun p => opp (f p))) ⊆ unusedSigns f := by
    intro t ht
    obtain ⟨p,pb,eq⟩ : ∃ p ∈ B, opp (f p) = t := Finset.mem_image.mp ht
    rw [← eq]
    change p ∈ sameColor c \ U at pb
    obtain ⟨pc,abs⟩ := Finset.mem_sdiff.mp pb
    apply (bareComplement K ho pref all p ?_).1
    intro s su ps
    exact abs (Finset.mem_biUnion.mpr ⟨s,freeOfHit su (mem_sameColor.mp pc) ps,Finset.mem_inter.mpr ⟨ps,pc⟩⟩)
  have inj : Set.InjOn (fun p => opp (f p)) (B : Set V) := by
    intro p pp q qq eq
    change p ∈ sameColor c \ U at pp
    change q ∈ sameColor c \ U at qq
    apply sameOwnerInjective ho ((mem_sameColor.mp (Finset.mem_sdiff.mp pp).1).trans (mem_sameColor.mp (Finset.mem_sdiff.mp qq).1).symm)
    simpa only [oppositeTwice] using congrArg opp eq
  have bound : (B.image (fun p => opp (f p))).card ≤ (unusedSigns f).card := Finset.card_le_card between
  rw [Finset.card_image_of_injOn inj] at bound
  have sub : U ⊆ sameColor c := by
    intro p pu
    obtain ⟨s,_,ps⟩ := Finset.mem_biUnion.mp pu
    exact (Finset.mem_inter.mp ps).2
  have rest : B.card + U.card = 21 := (Finset.card_sdiff_add_card_eq_card sub).trans ((by decide : ∀ c, (sameColor c).card=21) c)
  change 21 ≤ U.card + _
  omega
end Cached8101
#print axioms Cached8101.bareCoverage

