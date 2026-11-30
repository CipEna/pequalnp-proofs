import PEqualNP.Research.L_meta_8101.L_meta_8101_OwnerForest
namespace Cached8101.Matching
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] vertices core eligible gap

/-- Outside the tight subset, all chosen signs are distinct. Inside it,
every eligible sign is used. -/
theorem saturation (K : Candidate) {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {S} (tight : TightSet K (paired f).card S) :
    S.image f = S.biUnion (eligible K) ∧ Set.InjOn f ((Finset.univ \ S : Finset V) : Set V) ∧
    Disjoint (S.image f) ((Finset.univ \ S).image f) := by
  classical
  let R := Finset.univ \ S
  let N := S.biUnion (eligible K)
  let I := S.image f
  let J := R.image f
  have iu : I ⊆ N := by
    intro i hi
    obtain ⟨p,ps,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_biUnion.mpr ⟨p,ps,memEligible.mpr ⟨ho p,pref p⟩⟩
  have all : Finset.univ.image f = I ∪ J := by
    rw [← Finset.image_union]
    have eq : S ∪ R = Finset.univ := by
      apply Finset.eq_univ_iff_forall.mpr
      intro p
      by_cases ps : p ∈ S
      · exact Finset.mem_union_left _ ps
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,ps⟩)
    exact congrArg (Finset.image f) eq.symm
  have count := supportsCount ho
  rw [all] at count
  have edge := Finset.card_le_card iu
  have jr : J.card ≤ R.card := Finset.card_image_le
  have total : R.card + S.card = 42 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  have size : N.card + (paired f).card = S.card := tight.size
  have cap := Finset.card_union_le I J
  have overlap := Finset.card_union_add_card_inter I J
  have nothing : I ∩ J = ∅ := Finset.card_eq_zero.mp (by omega)
  exact ⟨Finset.eq_of_subset_of_card_le iu (by change N.card ≤ I.card; omega),
    Finset.injOn_of_card_image_eq (show (R.image f).card = R.card by change J.card = R.card; omega),
    Finset.disjoint_iff_inter_eq_empty.mpr nothing⟩

theorem allTaggedInside (K : Candidate) {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {S} (tight : TightSet K (paired f).card S) (c : Bool) :
    tagged f c ⊆ S := by
  classical
  obtain ⟨_,inj,sep⟩ := saturation K ho pref tight
  intro p pt
  obtain ⟨q,qc,eq,_⟩ := tagPartner ho pt
  have pc := mem_sameColor.mp (Finset.mem_filter.mp pt).1
  have qp : q ≠ p := fun e => negFlip c (qc.symm.trans ((congrArg color e).trans pc))
  by_contra out
  have pr : p ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,out⟩
  by_cases qs : q ∈ S
  · exact Finset.disjoint_left.mp sep (Finset.mem_image.mpr ⟨q,qs,eq⟩) (Finset.mem_image.mpr ⟨p,pr,rfl⟩)
  · exact qp (inj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,qs⟩) pr eq)

theorem unusedOutside (K : Candidate) {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {S} (tight : TightSet K (paired f).card S)
    {i p} (free : i ∈ unusedSigns f) (ok : i ∈ eligible K p) : p ∉ S := by
  intro ps
  obtain ⟨all,_,_⟩ := saturation K ho pref tight
  have hit : i ∈ S.image f := all ▸ Finset.mem_biUnion.mpr ⟨p,ps,ok⟩
  obtain ⟨v,_,vi⟩ := Finset.mem_image.mp hit
  exact memUnused.mp free v vi
end Cached8101.Matching
#print axioms Cached8101.Matching.saturation
#print axioms Cached8101.Matching.allTaggedInside
#print axioms Cached8101.Matching.unusedOutside
