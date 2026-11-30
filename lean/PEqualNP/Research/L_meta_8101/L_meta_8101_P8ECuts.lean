import PEqualNP.Research.L_meta_8101.L_meta_8101_P8ECharts
namespace Cached8101.CutEight
theorem crossTerm {L R : List N} {i j : N} (im : i∈L) (jm : j∈R) (pl pr) : {(i,j)}∈terms L R pl pr :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,im,List.mem_map.mpr ⟨j,jm,rfl⟩⟩))
theorem reciprocalTerm {L R T : List N} (sel : T=L ∨ T=R) {i j : N} (im : i∈T) (jm : j∈T) (ij : i<j) (pl pr) :
    {(i,j),(j,i)}∈terms L R pl pr := by
  apply List.mem_append_left; apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨T,by rcases sel with rfl|rfl <;> simp,
    List.mem_flatMap.mpr ⟨i,im,List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨jm,decide_eq_true ij⟩,rfl⟩⟩⟩
theorem leftTerm {L R : List N} {i : N} (im : i∈L) (pr) : {(i,8)}∈terms L R false pr := by
  apply List.mem_append_right
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨i,im,rfl⟩
theorem rightTerm {L R : List N} {j : N} (jm : j∈R) (pl) : {(8,j)}∈terms L R pl false := by
  apply List.mem_append_right
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨j,jm,rfl⟩
end Cached8101.CutEight
namespace Cached8101.Cross.Eight.Frame
open SixCore (core coreMem taggedInCore)
open Cached8101.CutEight (N Arc G terms trigger)
attribute [local irreducible] near core vertices
set_option maxHeartbeats 750000
variable {K : Candidate} {f : V→OperandId 20} {c : Bool}
def guard (p : Bool) (v : V) : Finset V:=if p then ∅ else {v}
theorem guardSize (p) (v : V) : (({v}:Finset V) \ guard p v).card=p.toNat:=by cases p <;> simp [guard]
theorem arcEq (J : Frame K f c) {i j} : J.chart.arc (index i) (index j) ↔ J.p i∈near (J.m j) := by
  unfold Chart.arc; rw [J.pc,J.mc]
theorem cutActual (J : Frame K f c) (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (k : (paired f).card=8) (leftLive : (liveLabels K f c).card≤4) (rightLive : (liveLabels K f (!c)).card≤4)
    (L R : List N) (pl pr : Bool) (tr : trigger L R pl pr) : ∃d∈terms L R pl pr,J.realize d := by
  classical
  by_contra! no
  let T:=L.toFinset.image index; let U:=R.toFinset.image index
  obtain ⟨nl,nr,tr⟩:=tr
  have ti : T⊆tags:=Finset.image_subset_iff.mpr fun i im => tag (fun eq => nl (eq ▸ List.mem_toFinset.mp im))
  have ui : U⊆tags:=Finset.image_subset_iff.mpr fun i im => tag (fun eq => nr (eq ▸ List.mem_toFinset.mp im))
  have relInd (S : List N) (sel : S=L ∨ S=R) :
      ∀i∈S.toFinset.image index,∀j∈S.toFinset.image index,¬J.chart.recip i j := by
    intro p pm q qm h
    obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp pm
    obtain ⟨j,jm,rfl⟩:=Finset.mem_image.mp qm
    have im' := List.mem_toFinset.mp im
    have jm' := List.mem_toFinset.mp jm
    have ne : i≠j:=fun eq => h.1 (congrArg index eq)
    have make {x y : N} (xm : x∈S) (ym : y∈S) (lt : x<y) (m : J.chart.recip (index x) (index y)) : False := by
      apply no _ (CutEight.reciprocalTerm sel xm ym lt pl pr)
      intro z zm
      rcases Finset.mem_insert.mp zm with rfl|zm
      · exact J.arcEq.mp m.2.1
      · exact Finset.mem_singleton.mp zm ▸ J.arcEq.mp m.2.2
    rcases lt_or_gt_of_ne ne with ij|ji
    · exact make im' jm' ij h
    · exact make jm' im' ji (J.chart.mutualSymm h)
  have il:=relInd L (Or.inl rfl); have ir:=relInd R (Or.inr rfl)
  have apart : ∀i∈T,∀j∈U,¬J.chart.arc i j := by
    intro p pm q qm pq
    obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp pm
    obtain ⟨j,jm,rfl⟩:=Finset.mem_image.mp qm
    apply no _ (CutEight.crossTerm (List.mem_toFinset.mp im) (List.mem_toFinset.mp jm) pl pr)
    exact fun z zm => Finset.mem_singleton.mp zm ▸ J.arcEq.mp pq
  let E:=guard pl (J.m 8)
  let F:=guard pr (J.p 8)
  have es : E⊆sameColor (!c):=by cases pl <;> simp [E,guard,mem_sameColor.mpr (coreMem.mp (J.ms 8)).1]
  have fs : F⊆sameColor c:=by cases pr <;> simp [F,guard,mem_sameColor.mpr (coreMem.mp (J.ps 8)).1]
  have missE (v) (vm : v∈T) (y) (ym : y∈E) (edge : J.chart.p v∈near y) : False := by
    obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp vm
    cases pl with
    | true => simpa [E,guard] using ym
    | false =>
      have eq : y=J.m 8:=Finset.mem_singleton.mp ym
      apply no _ (CutEight.leftTerm (R:=R) (List.mem_toFinset.mp im) pr)
      rw [J.pc,eq] at edge
      exact fun z zm => Finset.mem_singleton.mp zm ▸ edge
  have missF (v) (vm : v∈U) (x) (xm : x∈F) (edge : J.chart.m v∈near x) : False := by
    obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp vm
    cases pr with
    | true => simpa [F,guard] using xm
    | false =>
      have eq : x=J.p 8:=Finset.mem_singleton.mp xm
      apply no _ (CutEight.rightTerm (L:=L) (List.mem_toFinset.mp im) pl)
      rw [J.mc,eq] at edge
      exact fun z zm => Finset.mem_singleton.mp zm ▸ near_mem.mpr (near_mem.mp edge).symm
  have combined:=J.chart.budgetWith K ho pref ti ui il ir apart E F es fs missE missF
  have left:=J.chart.liveWith K ho pref ti il E es missE
  have right:=J.chart.flip.liveWith K ho pref ui (fun i im j jm h => ir i im j jm (J.chart.flipMutual.mp h)) F
    (by simpa only [Bool.not_not] using fs) missF
  have ec : (unpairedVertices K f c \ E).card=pl.toNat:=J.extraM ▸ guardSize _ _
  have fc : (unpairedVertices K f (!c) \ F).card=pr.toNat:=J.extraP ▸ guardSize _ _
  have tc : T.card=L.toFinset.card:=Finset.card_image_of_injective _ indexInj
  have uc : U.card=R.toFinset.card:=Finset.card_image_of_injective _ indexInj
  change T.card+U.card+2≤_ at combined; change T.card≤_ at left; change U.card≤_ at right
  rcases tr with h|h|h <;> omega
end Cached8101.Cross.Eight.Frame
#print axioms Cached8101.Cross.Eight.Frame.cutActual

