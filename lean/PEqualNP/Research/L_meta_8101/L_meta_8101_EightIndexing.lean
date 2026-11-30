import PEqualNP.Research.L_meta_8101.L_meta_8101_EightPlane
namespace Cached8101.EightSquare
open SixCore (core coreMem taggedInCore taggedEquiv)

theorem indexed (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) (sizes : ∀ c,(core K.A K.B c).card = 8) :
    Nonempty (Indexing K f) := by
  classical
  have count (c : Bool) : (tagged f c).card = 4 := (taggedCount ho c).trans four
  let a := ((tagged f true).orderIsoOfFin (count true)).toEquiv
  let b := a.trans ((taggedEquiv ho true).trans (taggedEquiv ho false).symm)
  have sub (c : Bool) := taggedInCore ho pref c
  have size (c : Bool) : (core K.A K.B c \ tagged f c).card = 4 := by
    rw [Finset.card_sdiff_of_subset (sub c),sizes,count]
  let tail (c : Bool) := ((core K.A K.B c \ tagged f c).orderIsoOfFin (size c)).toEquiv
  let P := joinEight (sub true) a (tail true)
  let L := joinEight (sub false) b (tail false)
  let point := P.toEmbedding.trans (Function.Embedding.subtype _)
  let line := L.toEmbedding.trans (Function.Embedding.subtype _)
  have pt (t) : point (tag t) = (a t).val := joinEightFirst ..
  have lt (t) : line (tag t) = (b t).val := joinEightFirst ..
  have matchTag (t) : f (point (tag t)) = f (line (tag t)) := by
    rw [pt,lt]
    exact (congrArg Subtype.val ((taggedEquiv ho false).apply_symm_apply ((taggedEquiv ho true) (a t)))).symm
  refine ⟨{ E := fun d => if d then line else point, vertices := ?_, matched := ?_, tagged := ?_ }⟩
  · intro d v
    cases d
    · constructor
      · intro hv
        let w : core K.A K.B true := ⟨v,hv⟩
        exact ⟨P.symm w,congrArg Subtype.val (P.apply_symm_apply w)⟩
      · rintro ⟨i,rfl⟩
        exact (P i).property
    · constructor
      · intro hv
        let w : core K.A K.B false := ⟨v,hv⟩
        exact ⟨L.symm w,congrArg Subtype.val (L.apply_symm_apply w)⟩
      · rintro ⟨i,rfl⟩
        exact (L i).property
  · intro d t
    cases d
    · exact matchTag t
    · exact (matchTag t).symm
  · intro d t
    cases d
    · change point (tag t) ∈ tagged f true
      rw [pt]; exact (a t).property
    · change line (tag t) ∈ tagged f false
      rw [lt]; exact (b t).property
end Cached8101.EightSquare
#print axioms Cached8101.EightSquare.indexed
