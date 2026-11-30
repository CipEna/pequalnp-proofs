import PEqualNP.Research.L_meta_8101.L_meta_8101_SixSixLayout
import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveExceptionalOmission
namespace Cached8101
open SixCore (core coreMem taggedInCore)

theorem noBroadThirdAgainstOne (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) {c j h g} (free : freeFor K f c = {j,h})
    (broad : core K.A K.B c ⊆ sector K c j) (sole : unpairedCoreSigns K f c = {g})
    (two : 2 ≤ (sector K (!c) h).card) : False := by
  classical
  obtain ⟨u,uh,v,vh,uv⟩ := Finset.one_lt_card.mp two
  apply fiveExceptionalOmission K ho ((taggedCount ho c).trans five) (G := vertices K.A K.B g)
    (H := near u ∩ near v) (taggedInCore ho pref c) (commonSmall u v uv)
  intro p pt
  obtain ⟨m,mc,mp,_⟩ := tagPartner ho pt
  have pc := mem_sameColor.mp (Finset.mem_filter.mp pt).1
  refine ⟨m,mp,?_⟩
  intro q hq
  obtain ⟨qp,qd⟩ := Finset.mem_erase.mp hq
  have qc := (coreMem.mp qd).1
  have req : p ∈ nearCover q := mem_nearCover.mpr (.inl ⟨pc.trans qc.symm,qp.symm⟩)
  obtain ⟨s,sp,ok⟩ := mem_realized K.covers (nearCovers q) (nearMinimal q) req
  have ps := mem_positions.mp sp
  have no : q ∉ vertices K.A K.B s := by
    intro hit
    have bad := mem_nearCover.mp (ok hit)
    simp at bad
  have neigh {x} (xs : x ∈ vertices K.A K.B s) (xc : color x = !c) : q ∈ near x :=
    near_mem.mpr ((mem_nearCover.mp (ok xs)).resolve_left
      (fun same => negFlip c (xc.symm.trans (same.1.trans qc)))).symm
  by_cases own : s = f p
  · exact .inl (neigh (own ▸ mp ▸ (ho m).1) mc)
  have possible := backupSignDestination K ho pref pc ps own
  rw [free,sole] at possible
  simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at possible
  rcases possible with (sj | sh) | sg
  · exact (no (sj ▸ (Finset.mem_inter.mp (broad qd)).1)).elim
  · obtain ⟨ui,uc⟩ := Finset.mem_inter.mp uh
    obtain ⟨vi,vc⟩ := Finset.mem_inter.mp vh
    exact .inr (.inl (Finset.mem_inter.mpr
      ⟨neigh (sh ▸ ui) (mem_sameColor.mp uc),neigh (sh ▸ vi) (mem_sameColor.mp vc)⟩))
  · exact .inr (.inr ⟨sg ▸ ps,sg ▸ no⟩)

/-- With five shared operands, six vertices without singleton signs on both
colors would leave all five tags with the same single exceptional omission. -/
theorem fiveNoSixSquare (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (sizes : ∀ c, (core K.A K.B c).card = 6) : False := by
  classical
  let c := true
  obtain ⟨j,h,free,broad,two⟩ := sixSixSigns K ho pref five sizes c
  obtain ⟨g,sole⟩ := Finset.card_eq_one.mp (sixExtraCount K ho pref five sizes c)
  exact noBroadThirdAgainstOne K ho pref five free broad sole two

theorem fiveCoreLowerBounds (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) :
    (∀ c, 6 ≤ (core K.A K.B c).card) ∧ ∃ c, 7 ≤ (core K.A K.B c).card := by
  have floor := fiveNeedsSix K ho pref five
  refine ⟨floor,?_⟩
  by_contra! low
  exact fiveNoSixSquare K ho pref five (fun c => by have := low c; have := floor c; omega)

end Cached8101
#print axioms Cached8101.fiveCoreLowerBounds
