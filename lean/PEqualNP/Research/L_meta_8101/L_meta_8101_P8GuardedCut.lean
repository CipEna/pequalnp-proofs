import PEqualNP.Research.L_meta_8101.L_meta_8101_P8ActiveCuts
namespace Cached8101.Cross.Chart
open SixCore (core coreMem taggedInCore)
variable {f : V→OperandId 20} {c : Bool} {I : Finset V}
attribute [local irreducible] core near vertices pureSigns unusedSigns
set_option maxHeartbeats 650000
theorem guardedCut (C : Chart f c I) (safe : V→Prop)
    (lightSafe : ∀j∈I,safe j → C.light j)
    (matching : ∀i∈I,∀j∈I,∀k∈I,C.recip i j → C.recip i k → j=k)
    (easy : ∀i∈I,∀j∈I,C.recip i j → safe i ∨ safe j) :
    ∃L⊆I,∃R⊆I,(∀i∈L,∀j∈L,¬C.recip i j) ∧ (∀i∈R,∀j∈R,¬C.recip i j) ∧
      (∀i∈L,∀j∈R,¬C.arc i j) ∧ I.card≤L.card+R.card ∧ ∀j∈R,safe j ∧ ∃i∈I,C.arc i j := by
  classical
  let first (i j : V) := safe i ∧ (¬safe j ∨ i<j)
  have orient {i j} (im : i∈I) (jm : j∈I) (r : C.recip i j) : first i j ∨ first j i := by
    obtain l|l := easy i im j jm r
    · by_cases m : safe j
      · rcases lt_or_gt_of_ne r.1 with h|h
        · exact Or.inl ⟨l,Or.inr h⟩
        · exact Or.inr ⟨m,Or.inr h⟩
      · exact Or.inl ⟨l,Or.inl m⟩
    · by_cases m : safe i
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
    have eq:=lightSafe j (ri jm) lightJ.1 i (li im) u ui e ju.2.2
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
  refine ⟨L,li,R,ri,il,ir,apart,by omega,?_⟩
  intro j jm
  obtain ⟨i,im,ji,h⟩:=(Finset.mem_filter.mp jm).2
  exact ⟨h.1,i,im,ji.2.2⟩

theorem budgetWith (K : Candidate) (C : Chart f c I)
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {L R : Finset V}
    (li : L⊆I) (ri : R⊆I) (il : ∀i∈L,∀j∈L,¬C.recip i j)
    (ir : ∀i∈R,∀j∈R,¬C.recip i j) (apart : ∀i∈L,∀j∈R,¬C.arc i j) :
    ∀(E F : Finset V), E⊆sameColor (!c) → F⊆sameColor c →
    (∀i∈L,∀u∈E,C.p i∉near u) → (∀j∈R,∀u∈F,C.m j∉near u) →
    L.card+R.card+2≤(paired f).card+(unpairedVertices K f c \ E).card+(unpairedVertices K f (!c) \ F).card := by
  classical
  intro E F es fs ep fp
  obtain ⟨X,xS,xC,xa⟩ := C.demandsWith K ho pref li ri il apart E es ep
  obtain ⟨Y,yS,yC,ya⟩ := C.flip.demandsWith K ho pref ri li
    (fun i im j jm h => ir i im j jm (C.flipMutual.mp h))
    (fun i im j jm h => apart j jm i im (C.flipArc.mp h)) F (by simpa only [Bool.not_not] using fs) fp
  have dis : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro s sx sy
    obtain ⟨i,im,hit⟩ := (xa s sx).1
    exact Finset.disjoint_left.mp (ya s sy).2 hit (Finset.mem_image_of_mem C.p im)
  let U:=unusedSigns f
  let P:=(unpairedVertices K f c \ E).image f
  let M:=(unpairedVertices K f (!c) \ F).image f
  have sub : X∪Y⊆(U∪P)∪M := by
    intro s sm
    rcases Finset.mem_union.mp sm with x|y
    · rcases Finset.mem_union.mp (xS x) with a|a
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mp a).1)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ a)
    · rcases Finset.mem_union.mp (yS y) with b|b
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mp b).1)
      · exact Finset.mem_union_right _ b
  have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have g := Finset.card_union_le U P
  have ps : P.card≤(unpairedVertices K f c \ E).card := Finset.card_image_le
  have ms : M.card≤(unpairedVertices K f (!c) \ F).card := Finset.card_image_le
  have u : U.card+2=(paired f).card := by unfold U unusedSigns; exact sharedUnusedCount ho
  rw [Finset.card_union_of_disjoint dis,xC,yC] at h
  omega
end Cached8101.Cross.Chart
#print axioms Cached8101.Cross.Chart.guardedCut
#print axioms Cached8101.Cross.Chart.budgetWith
