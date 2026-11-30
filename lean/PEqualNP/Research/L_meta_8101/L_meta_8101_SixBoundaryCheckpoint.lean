import PEqualNP.Research.L_meta_8101.L_meta_8101_AnchorPlane

namespace Cached8101
open SixCore (core coreMem taggedInCore taggedEquiv)

theorem excludesSixOpposite {A B : Fin 20 → Finset V} (hr : RepresentsCovers A B)
    {f : V → OperandId 20} (ho : ∀ v, Owns A B v (f v)) (pref : PrefersSingles A B f)
    (four : (paired f).card = 4) (c : Bool)
    (large : 7 ≤ (core A B c).card) (six : (core A B (!c)).card = 6) : False := by
  classical
  have count (d : Bool) : (tagged f d).card = 4 := (taggedCount ho d).trans four
  obtain ⟨S,tagS,sub,S7⟩ := Finset.exists_subsuperset_card_eq (taggedInCore ho pref c)
    (show (tagged f c).card ≤ 7 by rw [count]; decide) large
  let a := ((tagged f c).orderIsoOfFin (count c)).toEquiv
  let b := a.trans ((taggedEquiv ho c).trans (taggedEquiv ho (!c)).symm)
  have sc : (S \ tagged f c).card = 3 := by rw [Finset.card_sdiff_of_subset tagS,S7,count]
  have smallSub := taggedInCore ho pref (!c)
  have lc : (core A B (!c) \ tagged f (!c)).card = 2 := by rw [Finset.card_sdiff_of_subset smallSub,six,count]
  let x := ((S \ tagged f c).orderIsoOfFin sc).toEquiv
  let y := ((core A B (!c) \ tagged f (!c)).orderIsoOfFin lc).toEquiv
  let P := SevenCore.joinSeven tagS a x
  let L := SixCore.joinSix smallSub b y
  apply SixAnchor.impossibleIndexing hr ho pref four (c := c)
  refine {
    P := P.toEmbedding.trans (Function.Embedding.subtype _)
    L := L.toEmbedding.trans (Function.Embedding.subtype _)
    row := fun i => sub (P i).property
    col := ?_
    matched := ?_
  }
  · intro w
    constructor
    · intro hw
      let v : core A B (!c) := ⟨w,hw⟩
      exact ⟨L.symm v,congrArg Subtype.val (L.apply_symm_apply v)⟩
    · rintro ⟨i,rfl⟩
      exact (L i).property
  · intro z
    change f (P (SevenCore.first z)).val = f (L (SixCore.first z)).val
    rw [show (P (SevenCore.first z)).val = (a z).val from SevenCore.joinFirst ..,
      show (L (SixCore.first z)).val = (b z).val from SixCore.joinFirst ..]
    exact (congrArg Subtype.val ((taggedEquiv ho (!c)).apply_symm_apply ((taggedEquiv ho c) (a z)))).symm

/-- Counts of points and lines without singleton operands in the four-shared branch. -/
theorem refinedSixBoundary (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) :
    (∀ c, 7 ≤ (core K.A K.B c).card ∧ (core K.A K.B c).card ≤ 11) ∧
      ¬ ((core K.A K.B true).card = 7 ∧ (core K.A K.B false).card = 7) := by
  obtain ⟨bounds,someLarge,seven⟩ := refinedSevenCase K ho pref four
  refine ⟨fun c => ⟨?_,(bounds c).2⟩,seven⟩
  by_contra! low
  have six : (core K.A K.B c).card = 6 := by have := (bounds c).1; omega
  obtain ⟨d,hd⟩ := someLarge
  have ne : d ≠ c := fun eq => by rw [eq,six] at hd; omega
  have flip : (!d) = c := by revert ne; cases c <;> cases d <;> decide
  exact excludesSixOpposite K.covers ho pref four d hd (flip ▸ six)

end Cached8101
#print axioms Cached8101.excludesSixOpposite
#print axioms Cached8101.refinedSixBoundary
