import PEqualNP.Research.L_meta_8101.L_meta_8101_EligibleHall
import PEqualNP.Research.L_meta_8101.L_meta_8101_TagBackupDestinations
import PEqualNP.Research.L_meta_8101.L_meta_8101_FourSharedExclusion
namespace Cached8101.Matching
open SixCore (core coreMem)

noncomputable def eligible (K : Candidate) (p : V) : Finset (OperandId 20) := by
  classical
  exact Finset.univ.filter fun i => Owns K.A K.B p i ∧ ((∃ j, vertices K.A K.B j = {p}) → vertices K.A K.B i = {p})

theorem memEligible {K : Candidate} {p i} : i ∈ eligible K p ↔ Owns K.A K.B p i ∧
    ((∃ j, vertices K.A K.B j = {p}) → vertices K.A K.B i = {p}) := by
  classical
  simp [eligible]

theorem supportsCount {K : Candidate} {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v)) :
    (Finset.univ.image f).card + (paired f).card = 42 := by
  have eq : Finset.univ.image f = ownerSides f true ∪ ownerSides f false := by
    ext i
    constructor
    · intro hi
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hi
      cases h : color v
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v,mem_sameColor.mpr h,rfl⟩)
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,mem_sameColor.mpr h,rfl⟩)
    · intro hi
      rcases Finset.mem_union.mp hi with l|r <;> obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ‹_› <;> exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩
  rw [eq]
  simpa only [paired,ownerCount ho] using Finset.card_union_add_card_inter (ownerSides f true) (ownerSides f false)

theorem allAtLeastFive (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) : 5 ≤ (paired f).card := by
  classical
  let U := ownerSides f true ∪ ownerSides f false
  have count : U.card + (paired f).card = 42 := by
    simpa [U,paired,ownerCount ho] using Finset.card_union_add_card_inter (ownerSides f true) (ownerSides f false)
  have uc : U.card ≤ 40 := (Finset.card_le_univ _).trans_eq (by decide)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (paired f).card by omega)
  obtain ⟨p,l,cp,cl,ep,el,_⟩ := mixedAt ho hi
  have ne : p ≠ l := fun h => Bool.noConfusion ((h ▸ cp).symm.trans cl)
  have eq : f p = f l := ep.trans el.symm
  obtain ⟨jp,hp,_,up⟩ := unusedPure K.covers ho (noSingleton pref eq (ho l) ne)
  obtain ⟨jl,_,hsl,ul⟩ := unusedPure K.covers ho (noSingleton pref eq.symm (ho p) ne.symm)
  have distinct : jp ≠ jl := by rintro rfl; have e := mem_sameColor.mp (hsl hp); simp [cp,cl] at e
  have size := sharedUnusedCount ho
  have two : 1 < (unusedSigns f).card := Finset.one_lt_card.mpr ⟨jp,memUnused.mpr up,jl,memUnused.mpr ul,distinct⟩
  change (unusedSigns f).card + 2 = (paired f).card at size
  have nf : (paired f).card ≠ 4 := noFourShared K ho pref
  omega

noncomputable def gap (K : Candidate) (S : Finset V) := S.card - (S.biUnion (eligible K)).card

theorem gapLower (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (S : Finset V) : gap K S ≤ (paired f).card := by
  classical
  let R := Finset.univ \ S
  have cover : Finset.univ.image f ⊆ S.biUnion (eligible K) ∪ R.image f := by
    intro j ji
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ji
    by_cases vs : v ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v,vs,memEligible.mpr ⟨ho v,pref v⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,vs⟩,rfl⟩)
  have sizes := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have image : (R.image f).card ≤ R.card := Finset.card_image_le
  have rem : R.card + S.card = 42 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  have n := supportsCount ho
  unfold gap; omega

theorem chooseOptimal (K : Candidate) {k : Nat} (upper : ∀ S : Finset V, gap K S ≤ k) :
    ∃ f : V → OperandId 20, (∀ v, Owns K.A K.B v (f v)) ∧ PrefersSingles K.A K.B f ∧ (paired f).card ≤ k := by
  classical
  obtain ⟨f0,o0,p0⟩ := preferredOwners K.disjoint K.width K.covers
  let D : Finset (Fin k) := Finset.univ
  let A (v) := (eligible K v).disjSum D
  have hall (S : Finset V) (_ : S ⊆ Finset.univ) : S.card ≤ (S.biUnion A).card := by
    by_cases empty : S = ∅
    · simp [empty]
    obtain ⟨p,ps⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have eq : S.biUnion A = (S.biUnion (eligible K)).disjSum D := by
      ext z
      cases z with
      | inl i => simp [A,Finset.mem_biUnion]
      | inr i =>
        constructor
        · intro _
          exact Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)
        · intro _
          exact Finset.mem_biUnion.mpr ⟨p,ps,Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)⟩
    rw [eq,Finset.card_disjSum]
    have uk := upper S
    change S.card - (S.biUnion (eligible K)).card ≤ k at uk
    have dk : D.card = k := by simp [D]
    omega
  obtain ⟨m,inj,good⟩ := finiteHall Finset.univ A hall
  let f (p : V) := (m p).elim id (fun _ => f0 p)
  have valid (p) : f p ∈ eligible K p := by
    have mem := good p (Finset.mem_univ _)
    change m p ∈ (eligible K p).disjSum D at mem
    cases e : m p with
    | inl i => simpa [f,e] using (Finset.inl_mem_disjSum.mp (e ▸ mem))
    | inr i => simpa [f,e] using memEligible.mpr ⟨o0 p,p0 p⟩
  have ho (p) := (memEligible.mp (valid p)).1
  have pref : PrefersSingles K.A K.B f := fun p => (memEligible.mp (valid p)).2
  have incl : Finset.univ.image m ⊆ (Finset.univ.image f).disjSum D := by
    intro z hz
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hz
    cases e : m v with
    | inl i => exact Finset.inl_mem_disjSum.mpr (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,by simp [f,e]⟩)
    | inr i => exact Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)
  have lb := Finset.card_le_card incl
  rw [Finset.card_image_of_injOn inj,Finset.card_disjSum] at lb
  change 42 ≤ (Finset.univ.image f).card + D.card at lb
  have dk : D.card = k := by simp [D]
  have n := supportsCount ho
  exact ⟨f,ho,pref,by omega⟩

end Cached8101.Matching
#print axioms Cached8101.Matching.chooseOptimal

