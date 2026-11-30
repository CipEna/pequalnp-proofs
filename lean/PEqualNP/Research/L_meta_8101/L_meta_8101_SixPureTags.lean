import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveSixSquare
namespace Cached8101
open SixCore (core coreMem taggedInCore)

theorem onePureOnSix (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) {c} (six : (core K.A K.B c).card = 6) :
    ∃ j, pureSigns K f c = {j} ∧ core K.A K.B c ⊆ sector K c j := by
  have partition := freePartition K f (!c)
  simp only [Bool.not_not] at partition
  have card : (unusedSigns f).card + 2 = (paired f).card := sharedUnusedCount ho
  have two : 2 ≤ (freeFor K f (!c)).card := by
    by_contra! one
    have b := splitRequiresSeven K ho pref five (c := !c) (by omega)
    simp only [Bool.not_not] at b
    omega
  have cap := fiveFreeWidth K ho pref five (!c)
  obtain ⟨j,eq⟩ := Finset.card_eq_one.mp (show (pureSigns K f c).card = 1 by omega)
  refine ⟨j,eq,?_⟩
  intro p hp
  obtain ⟨i,hi,_,ps⟩ := corePureSign K ho (c := c) (p := p) hp
  rw [eq,Finset.mem_singleton] at hi
  exact hi ▸ (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ps).1,(Finset.mem_inter.mp ps).2⟩ : p ∈ sector K c i)

theorem pureNonempty (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (c : Bool) : (pureSigns K f c).Nonempty := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (core K.A K.B c).card by have := fiveCoreSize K ho pref five c; omega)
  obtain ⟨i,hi,_,_⟩ := corePureSign K ho (c := c) (p := p) hp
  exact ⟨i,hi⟩

/-- Any unowned sign meeting a tagged vertex of a six-vertex color is the
unique pure sign covering that core. -/
theorem cleanSixTags (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) {c} (six : (core K.A K.B c).card = 6) :
    ∃ k, core K.A K.B c ⊆ sector K c k ∧ ∀ p ∈ tagged f c, ∀ h ∈ unusedSigns f,
      p ∈ vertices K.A K.B h → h = k := by
  classical
  obtain ⟨k,kpure,kb⟩ := onePureOnSix K ho pref five six
  refine ⟨k,kb,?_⟩
  intro p pt h hu ph
  by_contra hk
  have pc := mem_sameColor.mp (Finset.mem_filter.mp pt).1
  have d := !c
  obtain ⟨j,jp⟩ := pureNonempty K ho pref five (!c)
  have jf := pureSubsetFree jp
  have hf : h ∈ freeFor K f (!c) := by
    apply Finset.mem_sdiff.mpr
    exact ⟨hu,by simpa [kpure,hk]⟩
  have hj : h ≠ j := fun e => negFlip c ((mem_sameColor.mp ((Finset.mem_filter.mp jp).2.2 (e ▸ ph))).symm.trans pc)
  have width := fiveFreeWidth K ho pref five (!c)
  have free : freeFor K f (!c) = {j,h} := (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset jf (Finset.singleton_subset_iff.mpr hf))
    (by simpa [hj.symm] using width)).symm
  have nh : h ∉ pureSigns K f (!c) := fun hh =>
    negFlip c ((mem_sameColor.mp ((Finset.mem_filter.mp hh).2.2 ph)).symm.trans pc)
  have broad : core K.A K.B (!c) ⊆ sector K (!c) j := by
    intro q qd
    obtain ⟨i,ip,ifree,iq⟩ := corePureSign K ho (c := !c) (p := q) qd
    rw [free,Finset.mem_insert,Finset.mem_singleton] at ifree
    exact ifree.resolve_right (fun e => nh (e ▸ ip)) ▸ iq
  have ct := (taggedCount ho c).trans five
  have count := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref c)
  obtain ⟨w,eq⟩ := Finset.card_eq_one.mp (show (core K.A K.B c \ tagged f c).card = 1 by omega)
  have sole : unpairedCoreSigns K f (!c) = {f w} := by simp [unpairedCoreSigns,eq]
  have two : 2 ≤ (sector K c h).card := by
    by_contra! one
    apply fiveTagCannotOwnUnused K ho pref five pt (memUnused.mp hu)
    refine ⟨ph,?_⟩
    intro q qh qc
    exact Finset.card_le_one.mp (by omega : (sector K c h).card ≤ 1) q
      (Finset.mem_inter.mpr ⟨qh,mem_sameColor.mpr (qc.trans pc)⟩) p (Finset.mem_inter.mpr ⟨ph,mem_sameColor.mpr pc⟩)
  exact noBroadThirdAgainstOne K ho pref five free broad sole (by simpa using two)

end Cached8101
#print axioms Cached8101.cleanSixTags
