import PEqualNP.Defs
namespace Cached8101.Matching
variable {α β : Type} [DecidableEq α] [DecidableEq β] [Nonempty β]

def HasMatch (S : Finset α) (A : α → Finset β) :=
  ∃ f : α → β, Set.InjOn f (↑S : Set α) ∧ ∀ p ∈ S, f p ∈ A p

/-- Join independently assigned parts whose chosen labels are disjoint. -/
private theorem joinMatch {S T : Finset α} {A : α → Finset β} {B : Finset β} (st : T ⊆ S)
    (left : ∃ f : α → β, Set.InjOn f (↑T : Set α) ∧ ∀ p ∈ T, f p ∈ A p ∧ f p ∈ B)
    (right : HasMatch (S \ T) (fun v => A v \ B)) : HasMatch S A := by
  classical
  obtain ⟨f,fi,fm⟩ := left
  obtain ⟨g,gi,gm⟩ := right
  let h (v) := if v ∈ T then f v else g v
  refine ⟨h,?_,?_⟩
  · intro p ps q qs eq
    by_cases pt : p ∈ T <;> by_cases qt : q ∈ T
    · exact fi pt qt (by simpa [h,pt,qt] using eq)
    · have bad := (Finset.mem_sdiff.mp (gm q (Finset.mem_sdiff.mpr ⟨qs,qt⟩))).2
      exact (bad (show g q ∈ B from (show f p = g q by simpa [h,pt,qt] using eq) ▸ (fm p pt).2)).elim
    · have bad := (Finset.mem_sdiff.mp (gm p (Finset.mem_sdiff.mpr ⟨ps,pt⟩))).2
      exact (bad (show g p ∈ B from (show f q = g p by simpa [h,pt,qt] using eq.symm) ▸ (fm q qt).2)).elim
    · exact gi (Finset.mem_sdiff.mpr ⟨ps,pt⟩) (Finset.mem_sdiff.mpr ⟨qs,qt⟩) (by simpa [h,pt,qt] using eq)
  · intro p ps
    by_cases pt : p ∈ T
    · simpa [h,pt] using (fm p pt).1
    · simpa [h,pt] using (Finset.mem_sdiff.mp (gm p (Finset.mem_sdiff.mpr ⟨ps,pt⟩))).1

private theorem unionRemove (X : Finset α) (A : α → Finset β) (B : Finset β) :
    X.biUnion (fun v => A v \ B) = X.biUnion A \ B := by
  ext y
  simp only [Finset.mem_biUnion,Finset.mem_sdiff]
  constructor
  · rintro ⟨x,hx,xy,out⟩; exact ⟨⟨x,hx,xy⟩,out⟩
  · rintro ⟨⟨x,hx,xy⟩,out⟩; exact ⟨x,hx,xy,out⟩

/-- Finite representatives on an arbitrary finite domain. A proper tight
part splits off. When there is no such part, any first representative works. -/
theorem finiteHall (S : Finset α) (A : α → Finset β)
    (hall : ∀ X ⊆ S, X.card ≤ (X.biUnion A).card) : HasMatch S A := by
  classical
  induction S using Finset.strongInductionOn generalizing A with
  | _ S ih =>
    by_cases emp : S = ∅
    · subst S
      exact ⟨fun _ => Classical.ofNonempty,by simp,by simp⟩
    by_cases tight : ∃ T ⊂ S, T.Nonempty ∧ (T.biUnion A).card = T.card
    · obtain ⟨T,lt,⟨p,pt⟩,eq⟩ := tight
      let B := T.biUnion A
      let R := S \ T
      have sub := Finset.ssubset_iff_subset_ne.mp lt
      obtain ⟨f,fi,fm⟩ := ih T lt A (fun X xs => hall X (xs.trans sub.1))
      apply joinMatch sub.1 (B := B) ⟨f,fi,fun q qt => ⟨fm q qt,Finset.mem_biUnion.mpr ⟨q,qt,fm q qt⟩⟩⟩
      have strict : R ⊂ S := (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
        ⟨p,sub.1 pt,fun pr => (Finset.mem_sdiff.mp pr).2 pt⟩
      apply ih R strict
      intro X xr
      have dis : Disjoint X T := Finset.disjoint_left.mpr (fun _ x t => (Finset.mem_sdiff.mp (xr x)).2 t)
      have big := hall (X ∪ T) (Finset.union_subset (xr.trans Finset.sdiff_subset) sub.1)
      rw [Finset.card_union_of_disjoint dis,Finset.union_biUnion] at big
      have sizes := Finset.card_sdiff_add_card_eq_card (show B ⊆ X.biUnion A ∪ B from Finset.subset_union_right)
      have rem : (X.biUnion A ∪ B) \ B = X.biUnion A \ B := by ext y; simp
      rw [rem] at sizes
      change X.card + T.card ≤ (X.biUnion A ∪ B).card at big
      change B.card = T.card at eq
      rw [unionRemove]; omega
    · obtain ⟨p,ps⟩ := Finset.nonempty_iff_ne_empty.mpr emp
      have pos := hall {p} (Finset.singleton_subset_iff.mpr ps)
      simp only [Finset.card_singleton,Finset.singleton_biUnion] at pos
      obtain ⟨y,yp⟩ := Finset.card_pos.mp pos
      let T : Finset α := {p}
      have st : T ⊆ S := Finset.singleton_subset_iff.mpr ps
      apply joinMatch st (B := {y}) ⟨fun _ => y,fun a at' b bt _ => (Finset.mem_singleton.mp at').trans (Finset.mem_singleton.mp bt).symm,
        fun q qt => ⟨Finset.mem_singleton.mp qt ▸ yp,Finset.mem_singleton_self _⟩⟩
      have strict : S \ T ⊂ S := (Finset.ssubset_iff_of_subset Finset.sdiff_subset).mpr
        ⟨p,ps,fun pr => (Finset.mem_sdiff.mp pr).2 (Finset.mem_singleton_self _)⟩
      apply ih (S \ T) strict
      intro X xr
      by_cases x0 : X = ∅
      · simp [x0]
      have xs : X ⊆ S := xr.trans Finset.sdiff_subset
      have lt : X ⊂ S := (Finset.ssubset_iff_of_subset xs).mpr
        ⟨p,ps,fun px => (Finset.mem_sdiff.mp (xr px)).2 (Finset.mem_singleton_self _)⟩
      have gap := hall X xs
      have ne : (X.biUnion A).card ≠ X.card := fun eq => tight ⟨X,lt,Finset.nonempty_iff_ne_empty.mpr x0,eq⟩
      rw [unionRemove]
      have bound := Finset.card_le_card_sdiff_add_card (s := X.biUnion A) (t := {y})
      simp only [Finset.card_singleton] at bound
      omega
end Cached8101.Matching
#print axioms Cached8101.Matching.finiteHall

