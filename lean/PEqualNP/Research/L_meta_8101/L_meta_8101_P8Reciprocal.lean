import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Cuts
namespace Cached8101.Cross.Chart
open SixCore (core)
attribute [local irreducible] near core
set_option maxHeartbeats 650000
variable {f : V→OperandId 20} {c : Bool} {I : Finset V}
def light (C : Chart f c I) (i : V) := ∀j∈I,∀k∈I,C.arc j i → C.arc k i → j=k

/-- A reciprocal pair can be charged once on each shore if its light
column is selected and its unique source row is omitted. Other pairs do
not interfere provided the reciprocal relation is a matching. -/
theorem matchingCut (K : Candidate) (C : Chart f c I)
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (matching : ∀i∈I,∀j∈I,∀k∈I,C.recip i j → C.recip i k → j=k)
    (easy : ∀i∈I,∀j∈I,C.recip i j → C.light i ∨ C.light j) :
    I.card+(paired f).card+2≤(core K.A K.B c).card+(core K.A K.B (!c)).card := by
  classical
  let first (i j : V) := C.light i ∧ (¬C.light j ∨ i<j)
  have orient {i j} (im : i∈I) (jm : j∈I) (r : C.recip i j) : first i j ∨ first j i := by
    obtain l|l := easy i im j jm r
    · by_cases m : C.light j
      · rcases lt_or_gt_of_ne r.1 with h|h
        · exact Or.inl ⟨l,Or.inr h⟩
        · exact Or.inr ⟨m,Or.inr h⟩
      · exact Or.inl ⟨l,Or.inl m⟩
    · by_cases m : C.light i
      · rcases lt_or_gt_of_ne r.1 with h|h
        · exact Or.inl ⟨m,Or.inr h⟩
        · exact Or.inr ⟨l,Or.inr h⟩
      · exact Or.inr ⟨l,Or.inl m⟩
  have asymmetric {i j} (a : first i j) (b : first j i) : False :=
    (lt_asymm (a.2.resolve_left (not_not.mpr b.1))) (b.2.resolve_left (not_not.mpr a.1))
  let R := I.filter fun i => ∃j∈I,C.recip i j ∧ first i j
  let D := I.filter fun j => ∃i∈R,C.recip i j
  let L := I \ D
  have ri : R⊆I := Finset.filter_subset _ _
  have di : D⊆I := Finset.filter_subset _ _
  have li : L⊆I := Finset.sdiff_subset
  have il : ∀i∈L,∀j∈L,¬C.recip i j := by
    intro i im j jm r
    rcases orient (li im) (li jm) r with a|a
    · have ir : i∈R:=Finset.mem_filter.mpr ⟨li im,j,li jm,r,a⟩
      exact (Finset.mem_sdiff.mp jm).2 (Finset.mem_filter.mpr ⟨li jm,i,ir,r⟩)
    · have jr : j∈R:=Finset.mem_filter.mpr ⟨li jm,i,li im,C.mutualSymm r,a⟩
      exact (Finset.mem_sdiff.mp im).2 (Finset.mem_filter.mpr ⟨li im,j,jr,C.mutualSymm r⟩)
  have ir : ∀i∈R,∀j∈R,¬C.recip i j := by
    intro i im j jm r
    obtain ⟨u,ui,iu,one⟩:=(Finset.mem_filter.mp im).2
    obtain ⟨v,vi,jv,two⟩:=(Finset.mem_filter.mp jm).2
    have uj:=matching i (ri im) u ui j (ri jm) iu r
    have vi':=matching j (ri jm) v vi i (ri im) jv (C.mutualSymm r)
    exact asymmetric (uj ▸ one) (vi' ▸ two)
  have apart : ∀i∈L,∀j∈R,¬C.arc i j := by
    intro i im j jm e
    obtain ⟨u,ui,ju,lightJ⟩:=(Finset.mem_filter.mp jm).2
    have eq:=lightJ.1 i (li im) u ui e ju.2.2
    exact (Finset.mem_sdiff.mp im).2 (eq ▸ Finset.mem_filter.mpr ⟨ui,j,jm,ju⟩)
  have ex (i : V) : ∃j, i∈R → j∈I ∧ C.recip i j := by
    by_cases h : i∈R
    · obtain ⟨j,jm,r,_⟩:=(Finset.mem_filter.mp h).2
      exact ⟨j,fun _ => ⟨jm,r⟩⟩
    · exact ⟨i,fun x => (h x).elim⟩
  choose other prop using ex
  have cover : D⊆R.image other := by
    intro j jm
    obtain ⟨i,im,r⟩ := (Finset.mem_filter.mp jm).2
    exact Finset.mem_image.mpr ⟨i,im,matching i (ri im) _ (prop i im).1 _ (di jm) (prop i im).2 r⟩
  have size:= (Finset.card_le_card cover).trans Finset.card_image_le
  have card : L.card+D.card=I.card := Finset.card_sdiff_add_card_eq_card di
  have cap := C.cutBudget K ho pref li ri il ir apart
  omega

/-- One exceptional column is harmless when every row meets at most
one of the remaining columns. Only its own row could give it multiple
reciprocal partners, and all of those would be nonexceptional. -/
theorem oneExceptional (K : Candidate) (C : Chart f c I)
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (H : V→Prop) (uniqueHeavy : ∀i∈I,∀j∈I,H i → H j → i=j)
    (ordinary : ∀i∈I,¬H i → C.light i)
    (row : ∀i∈I,H i → ∀j∈I,∀k∈I,¬H j → ¬H k → C.arc i j → C.arc i k → j=k) :
    I.card+(paired f).card+2≤(core K.A K.B c).card+(core K.A K.B (!c)).card := by
  apply C.matchingCut K ho pref
  · intro i im j jm k km ij ik
    by_cases h : H i
    · exact row i im h j jm k km (fun hj => ij.1 (uniqueHeavy i im j jm h hj))
        (fun hk => ik.1 (uniqueHeavy i im k km h hk)) ij.2.1 ik.2.1
    · exact ordinary i im h j jm k km ij.2.2 ik.2.2
  · intro i im j jm ij
    by_cases h : H i
    · exact Or.inr (ordinary j jm (fun hj => ij.1 (uniqueHeavy i im j jm h hj)))
    · exact Or.inl (ordinary i im h)
end Cached8101.Cross.Chart
#print axioms Cached8101.Cross.Chart.matchingCut
#print axioms Cached8101.Cross.Chart.oneExceptional
