import PEqualNP.Research.L_meta_8101.L_meta_8101_P8TangentLabels
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8ActiveCuts
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns unusedSigns
set_option maxHeartbeats 700000

theorem activeIncident {K : Candidate} {f : V→OperandId 20} {c u} (h : u∈activeOwners K f c) :
    u∈unpairedVertices K f c ∧ ∃p∈tagged f c,p∈near u := by
  classical
  obtain ⟨un,out⟩:=Finset.mem_sdiff.mp h
  refine ⟨un,?_⟩
  by_contra! nope
  exact out (Finset.mem_filter.mpr ⟨un,Finset.disjoint_left.mpr (fun p pu pt => nope p pt pu)⟩)

/-- If all tagged lines are precisely the private tangents of the tagged
points, only nontangent unpaired lines can pay for an independent cut. -/
theorem alignedTangents (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (D : Tangents (core K.A K.B c) (core K.A K.B (!c)))
    (aligned : tagged f (!c)=(tagged f c).image D.t) :
    (core K.A K.B c).card+2≤(core K.A K.B (!c)).card := by
  classical
  let A:=core K.A K.B c
  let B:=core K.A K.B (!c)
  let P:=tagged f c
  let M:=tagged f (!c)
  have pa : P⊆A:=taggedInCore ho pref _
  have mb : M⊆B:=taggedInCore ho pref _
  have uniq {x p : V} (xa : x∈A) (pp : p∈A) (px : p∈near (D.t x)) : p=x :=
    Finset.card_le_one.mp ((D.deg x xa).le : (A.filter (fun y => y∈near (D.t x))).card≤1) _
      (Finset.mem_filter.mpr ⟨pp,px⟩) _ (Finset.mem_filter.mpr ⟨xa,D.inc x xa⟩)
  have blocked : activeOwners K f (!c)=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
    intro u um
    obtain ⟨un,y,ym,yu⟩:=activeIncident um
    have uu : u∈A \ P:=by simpa only [unpairedVertices,Bool.not_not] using un
    obtain ⟨x,xp,rfl⟩:=Finset.mem_image.mp (aligned ▸ ym)
    have eq:=uniq (pa xp) (Finset.mem_sdiff.mp uu).1 (near_mem.mpr (near_mem.mp yu).symm)
    exact (Finset.mem_sdiff.mp uu).2 (eq ▸ xp))
  have costs : activeOwners K f c⊆B \ A.image D.t := by
    intro u um
    obtain ⟨un,p,pt,pu⟩:=activeIncident um
    obtain ⟨ub,nt⟩:=Finset.mem_sdiff.mp un
    refine Finset.mem_sdiff.mpr ⟨ub,?_⟩
    intro tangent
    obtain ⟨x,xa,eq⟩:=Finset.mem_image.mp tangent
    have same:=uniq xa (pa pt) (eq ▸ pu)
    exact nt (aligned ▸ Finset.mem_image.mpr ⟨p,pt,same ▸ eq⟩)
  have card:=Finset.card_le_card costs
  have ii : A.image D.t⊆B:=Finset.image_subset_iff.mpr D.inside
  have remain:=Finset.card_sdiff_add_card_eq_card ii
  rw [Finset.card_image_of_injOn D.inj] at remain
  change (B \ A.image D.t).card+A.card=B.card at remain
  obtain ⟨C⟩:=tagsChart K ho c
  have light (i) (im : i∈P) : C.light i := by
    obtain ⟨x,xp,eq⟩:=Finset.mem_image.mp (aligned ▸ C.taggedM i im)
    intro j jm k km ji ki
    apply C.injP jm km
    have jx:=uniq (pa xp) (pa (C.taggedP j jm)) (show C.p j∈near (D.t x) from eq ▸ ji)
    have kx:=uniq (pa xp) (pa (C.taggedP k km)) (show C.p k∈near (D.t x) from eq ▸ ki)
    exact jx.trans kx.symm
  obtain ⟨L,li,R,ri,il,ir,apart,count⟩:=C.chooseCut
    (fun i im j jm k km ij ik => light i im j jm k km ij.2.2 ik.2.2)
    (fun i im _ _ _ => Or.inl (light i im))
  have bound:=C.activeCut K ho pref li ri il ir apart
  rw [blocked,Finset.card_empty] at bound
  rw [taggedCount ho c] at count
  change A.card+2≤B.card
  omega

/-- Complete exclusion of the twelve-crossing equality case, for all
shared-sign counts and all operand layouts. -/
theorem nineTenAtLeastThirteen (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=10) :
    13≤edges (core K.A K.B c) (core K.A K.B (!c)) := by
  have ap : core K.A K.B c⊆sameColor c:=fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have bp : core K.A K.B (!c)⊆sameColor (!c):=fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have lo:=(fourBounds ap bp).2.2.1 a b
  by_contra! low
  have e : edges (core K.A K.B c) (core K.A K.B (!c))=12:=by omega
  have k:=twelveAtMostEight K ho pref a b e
  have q:=smallTwelveNeedsTwo K ho pref (c:=!c) (by simpa only [Bool.not_not] using a) b (by simpa only [Bool.not_not] using e)
  simp only [Bool.not_not] at q
  obtain ⟨D⟩:=actualTangents ap bp a b e
  obtain ⟨_,_,aligned⟩:=tangentTagBalance K ho pref D b k q
  have bound:=alignedTangents K ho pref D aligned
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.alignedTangents
#print axioms Cached8101.Cross.nineTenAtLeastThirteen
