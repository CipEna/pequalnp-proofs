import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Index
namespace Cached8101.CutNine
theorem crossTerm {L R : List N} {i j : N} (im : i∈L) (jm : j∈R) : {(i,j)}∈terms L R :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,im,List.mem_map.mpr ⟨j,jm,rfl⟩⟩)
theorem reciprocalTerm {L R T : List N} (sel : T=L ∨ T=R) {i j : N} (im : i∈T) (jm : j∈T) (ij : i<j) :
    {(i,j),(j,i)}∈terms L R := by
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨T,by rcases sel with rfl|rfl <;> simp,
    List.mem_flatMap.mpr ⟨i,im,List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨jm,decide_eq_true ij⟩,rfl⟩⟩⟩
end Cached8101.CutNine
namespace Cached8101.Cross.Index
open SixCore (core taggedInCore)
open Cached8101.CutNine (N G Arc Theory trigger terms)
attribute [local irreducible] core near
set_option maxHeartbeats 650000

theorem cutActual (K : Candidate) {f : V→OperandId 20} {c I} {C : Chart f c I} (J : Index C)
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=9) (k : (paired f).card=9)
    (L R : List N) (tr : trigger L R) : ∃d∈terms L R,J.realize d := by
  classical
  by_contra! no
  let T := L.toFinset.image J.v
  let U := R.toFinset.image J.v
  have ti : T⊆I := Finset.image_subset_iff.mpr (fun i _ => J.inside i)
  have ui : U⊆I := Finset.image_subset_iff.mpr (fun i _ => J.inside i)
  have relInd (S : List N) (sel : S=L ∨ S=R) :
      ∀i∈S.toFinset.image J.v,∀j∈S.toFinset.image J.v,¬C.recip i j := by
    intro p pm q qm h
    obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp pm
    obtain ⟨j,jm,rfl⟩:=Finset.mem_image.mp qm
    have im' := List.mem_toFinset.mp im
    have jm' := List.mem_toFinset.mp jm
    have ne : i≠j := fun eq => h.1 (congrArg J.v eq)
    have make {x y : N} (xm : x∈S) (ym : y∈S) (lt : x<y) (m : C.recip (J.v x) (J.v y)) : False := by
      apply no _ (CutNine.reciprocalTerm sel xm ym lt)
      intro z zm
      rcases Finset.mem_insert.mp zm with rfl|zm
      · exact m.2.1
      · exact Finset.mem_singleton.mp zm ▸ m.2.2
    rcases lt_or_gt_of_ne ne with ij|ji
    · exact make im' jm' ij h
    · exact make jm' im' ji (C.mutualSymm h)
  have il:=relInd L (Or.inl rfl)
  have ir:=relInd R (Or.inr rfl)
  have apart : ∀i∈T,∀j∈U,¬C.arc i j := by
    intro p pm q qm pq
    obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp pm
    obtain ⟨j,jm,rfl⟩:=Finset.mem_image.mp qm
    apply no _ (CutNine.crossTerm (List.mem_toFinset.mp im) (List.mem_toFinset.mp jm))
    intro z zm
    exact Finset.mem_singleton.mp zm ▸ pq
  have z:=C.cutBudget K ho pref ti ui il ir apart
  have left:=singleShore K C ho pref ti il b k
  have right:=singleShore K C.flip ho pref ui (fun i im j jm h => ir i im j jm (C.flipMutual.mp h)) (by simpa only [Bool.not_not] using a) k
  have tcard : T.card=L.toFinset.card:=Finset.card_image_of_injective _ J.v.injective
  have ucard : U.card=R.toFinset.card:=Finset.card_image_of_injective _ J.v.injective
  change T.card+U.card+_+2≤_ at z
  change T.card≤6 at left; change U.card≤6 at right
  rcases tr with tr|tr|tr <;> omega

theorem actualTheory (K : Candidate) {f : V→OperandId 20} {c I} (C : Chart f c I)
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=9) (k : (paired f).card=9)
    (total : edges (core K.A K.B c) (core K.A K.B (!c))≤11)
    (rows : ∀p∈core K.A K.B c,degree (core K.A K.B (!c)) p≤2)
    (cols : ∀y∈core K.A K.B (!c),degree (core K.A K.B c) y≤2) : Theory (possible C) := by
  have ap (J : Index C) (i : N) := taggedInCore ho pref c (C.taggedP _ (J.inside i))
  have bp (J : Index C) (i : N) := taggedInCore ho pref (!c) (C.taggedM _ (J.inside i))
  constructor
  · rintro g ⟨J,H⟩; exact (J.room H (ap J) (bp J)).trans total
  · rintro g ⟨J,H⟩ i; exact (J.rowCount H (bp J) i).trans (rows _ (ap J i))
  · rintro g ⟨J,H⟩ i; exact (J.colCount H (ap J) i).trans (cols _ (bp J i))
  · rintro g ⟨J,H⟩; exact J.noSquare H
  · rintro g L R tr ⟨J,H⟩
    obtain ⟨d,dm,D⟩:=J.cutActual K ho pref a b k L R tr
    exact ⟨d,dm,J,fun z zm => (Finset.mem_union.mp zm).elim (H z) (D z)⟩
  · rintro g h u inj sub ⟨J,H⟩
    let Q : Index C := ⟨⟨J.v ∘ u,J.v.injective.comp inj⟩,fun i => J.inside (u i)⟩
    exact ⟨Q,fun z zm => H _ (sub (Finset.mem_image_of_mem _ zm))⟩
end Cached8101.Cross.Index
#print axioms Cached8101.Cross.Index.actualTheory
