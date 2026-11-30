import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenOwners

namespace Cached8101.SevenCore

open SixCore (core coreMem glue taggedEquiv)

noncomputable def joinSeven {P M : Finset V} (sub : M ⊆ P) (a : Fin 4 ≃ ↥M) (b : Fin 3 ≃ ↥(P \ M)) :
    Fin 7 ≃ ↥P := finSumFinEquiv.symm.trans ((a.sumCongr b).trans (glue sub))

theorem joinFirst {P M : Finset V} (sub : M ⊆ P) (a : Fin 4 ≃ ↥M) (b : Fin 3 ≃ ↥(P \ M)) (i : Fin 4) :
    (joinSeven sub a b (first i)).val = (a i).val := by
  change (((a.sumCongr b).trans (glue sub)) (finSumFinEquiv.symm (Fin.castAdd 3 i))).val = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem sevenProducesModel {A B : Fin 20 → Finset V} (hr : RepresentsCovers A B)
    {f : V → OperandId 20} (ho : ∀ v, Owns A B v (f v)) (pref : PrefersSingles A B f)
    (four : (paired f).card = 4) (size : ∀ c, (core A B c).card = 7) : ∃ m : Model, QueryConditions m := by
  classical
  have sub (c : Bool) : tagged f c ⊆ core A B c := by
    intro v hv
    obtain ⟨l,cl,eq,_⟩ := tagPartner ho hv
    have cv := mem_sameColor.mp (Finset.mem_filter.mp hv).1
    have ne : v ≠ l := fun h => negFlip c (cl.symm.trans ((congrArg color h).symm.trans cv))
    exact coreMem.mpr ⟨cv,noSingleton pref eq.symm (ho l) ne⟩
  have count (c : Bool) : (tagged f c).card = 4 := (taggedCount ho c).trans four
  have rest (c : Bool) : ((core A B c) \ (tagged f c)).card = 3 := by
    rw [Finset.card_sdiff_of_subset (sub c),size,count]
  let a : Fin 4 ≃ ↥(tagged f true) := ((tagged f true).orderIsoOfFin (count true)).toEquiv
  let cross := (taggedEquiv ho true).trans (taggedEquiv ho false).symm
  let b : Fin 4 ≃ ↥(tagged f false) := a.trans cross
  let tails (c : Bool) : Fin 3 ≃ ↥((core A B c) \ (tagged f c)) :=
    (((core A B c) \ (tagged f c)).orderIsoOfFin (rest c)).toEquiv
  let p := joinSeven (sub true) a (tails true)
  let l := joinSeven (sub false) b (tails false)
  let e : Embedding := {
    point := p.toEmbedding.trans (Function.Embedding.subtype _)
    line := l.toEmbedding.trans (Function.Embedding.subtype _)
    cp := fun i => (coreMem.mp (p i).property).1
    cl := fun i => (coreMem.mp (l i).property).1 }
  apply labelledModel hr ho pref four e
  constructor
  · intro i
    change f (p (first i)).val = f (l (first i)).val
    rw [show (p (first i)).val = (a i).val from joinFirst ..,
        show (l (first i)).val = (b i).val from joinFirst ..]
    have eq := (taggedEquiv ho false).apply_symm_apply ((taggedEquiv ho true) (a i))
    exact (congrArg Subtype.val eq).symm
  · intro v
    constructor
    · intro hn
      cases h : color v
      · let j : core A B false := ⟨v,coreMem.mpr ⟨h,hn⟩⟩
        exact Or.inr ⟨l.symm j,congrArg Subtype.val (l.apply_symm_apply j)⟩
      · let j : core A B true := ⟨v,coreMem.mpr ⟨h,hn⟩⟩
        exact Or.inl ⟨p.symm j,congrArg Subtype.val (p.apply_symm_apply j)⟩
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact (coreMem.mp (p i).property).2
      · exact (coreMem.mp (l i).property).2

end Cached8101.SevenCore

#print axioms Cached8101.SevenCore.sevenProducesModel
