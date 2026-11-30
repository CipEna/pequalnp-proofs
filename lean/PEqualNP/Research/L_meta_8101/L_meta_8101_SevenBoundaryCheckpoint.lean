import PEqualNP.Research.L_meta_8101.L_meta_8101_ThreePlane

namespace Cached8101
open SixCore (core coreMem taggedInCore taggedEquiv)

noncomputable def joinEight {P M : Finset V} (sub : M ⊆ P) (a : Fin 4 ≃ ↥M) (b : Fin 4 ≃ ↥(P \ M)) :
    Fin 8 ≃ ↥P := finSumFinEquiv.symm.trans ((a.sumCongr b).trans (SixCore.glue sub))

theorem joinEightFirst {P M : Finset V} (sub : M ⊆ P) (a : Fin 4 ≃ ↥M) (b : Fin 4 ≃ ↥(P \ M)) (i : Fin 4) :
    (joinEight sub a b (ThreeBackup.tagP i)).val = (a i).val := by
  change (((a.sumCongr b).trans (SixCore.glue sub)) (finSumFinEquiv.symm (Fin.castAdd 4 i))).val = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem excludesSevenOpposite (K : Candidate)
    {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) (c : Bool)
    (large : 8 ≤ (core K.A K.B c).card) (seven : (core K.A K.B (!c)).card = 7) : False := by
  classical
  have count (d : Bool) : (tagged f d).card = 4 := (taggedCount ho d).trans four
  obtain ⟨S,tagS,sub,S8⟩ := Finset.exists_subsuperset_card_eq (taggedInCore ho pref c)
    (show (tagged f c).card ≤ 8 by rw [count]; decide) large
  let a := ((tagged f c).orderIsoOfFin (count c)).toEquiv
  let b := a.trans ((taggedEquiv ho c).trans (taggedEquiv ho (!c)).symm)
  have sc : (S \ tagged f c).card = 4 := by rw [Finset.card_sdiff_of_subset tagS,S8,count]
  have smallSub := taggedInCore ho pref (!c)
  have lc : (core K.A K.B (!c) \ tagged f (!c)).card = 3 := by rw [Finset.card_sdiff_of_subset smallSub,seven,count]
  let x := ((S \ tagged f c).orderIsoOfFin sc).toEquiv
  let y := ((core K.A K.B (!c) \ tagged f (!c)).orderIsoOfFin lc).toEquiv
  let P := joinEight tagS a x
  let L := SevenCore.joinSeven smallSub b y
  apply ThreeBackup.impossibleIndexing K ho pref four large
  refine {
    P := P.toEmbedding.trans (Function.Embedding.subtype _)
    L := L.toEmbedding.trans (Function.Embedding.subtype _)
    row := fun i => sub (P i).property
    col := ?_
    columnTag := ?_
    matched := ?_
  }
  · intro w
    constructor
    · intro hw
      let v : core K.A K.B (!c) := ⟨w,hw⟩
      exact ⟨L.symm v,congrArg Subtype.val (L.apply_symm_apply v)⟩
    · rintro ⟨i,rfl⟩
      exact (L i).property
  · intro z
    change (L (SevenCore.first z)).val ∈ tagged f (!c)
    rw [show (L (SevenCore.first z)).val = (b z).val from SevenCore.joinFirst ..]
    exact (b z).property
  · intro z
    change f (P (ThreeBackup.tagP z)).val = f (L (SevenCore.first z)).val
    rw [show (P (ThreeBackup.tagP z)).val = (a z).val from joinEightFirst ..,
      show (L (SevenCore.first z)).val = (b z).val from SevenCore.joinFirst ..]
    exact (congrArg Subtype.val ((taggedEquiv ho (!c)).apply_symm_apply ((taggedEquiv ho c) (a z)))).symm

/-- Both colors have at least eight vertices without singleton operands. -/
theorem refinedSevenBoundary (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) :
    ∀ c, 8 ≤ (core K.A K.B c).card ∧ (core K.A K.B c).card ≤ 11 := by
  obtain ⟨bounds,notBoth⟩ := refinedSixBoundary K ho pref four
  intro c
  refine ⟨?_,(bounds c).2⟩
  by_contra! low
  have eq7 : (core K.A K.B c).card = 7 := by have := (bounds c).1; omega
  have ne : (core K.A K.B (!c)).card ≠ 7 := by
    intro h
    cases c <;> simp_all
  have enough : 8 ≤ (core K.A K.B (!c)).card := by have := (bounds (!c)).1; omega
  exact excludesSevenOpposite K ho pref four (!c) enough (by simpa using eq7)

end Cached8101
#print axioms Cached8101.excludesSevenOpposite
#print axioms Cached8101.refinedSevenBoundary
