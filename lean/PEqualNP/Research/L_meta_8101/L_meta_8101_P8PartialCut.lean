import PEqualNP.Research.L_meta_8101.L_meta_8101_P8GuardedCut
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8TwelveClosure
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns unusedSigns
set_option maxHeartbeats 700000
/-- At most one selected line may be outside an underlying private-tangent
matching. If every selected tangent of a tagged point is itself tagged,
the cut can avoid every unpaired point and all but one unpaired line. -/
theorem partialTangentImpossible (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    {B' : Finset V} (bb : core K.A K.B (!c)⊆B')
    (D : Tangents (core K.A K.B c) B')
    (rare : (core K.A K.B (!c) \ (core K.A K.B c).image D.t).card≤1)
    (aligned : (tagged f c).image D.t ∩ core K.A K.B (!c) ⊆ tagged f (!c)) : False := by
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
  have costs : activeOwners K f c⊆B \ A.image D.t := by
    intro u um
    obtain ⟨un,p,pt,pu⟩:=activeIncident um
    obtain ⟨ub,nt⟩:=Finset.mem_sdiff.mp un
    refine Finset.mem_sdiff.mpr ⟨ub,?_⟩
    intro tangent
    obtain ⟨x,xa,eq⟩:=Finset.mem_image.mp tangent
    have same:=uniq xa (pa pt) (eq ▸ pu)
    exact nt (aligned (Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨p,pt,same ▸ eq⟩,ub⟩))
  obtain ⟨C⟩:=tagsChart K ho c
  let safe (i : V):=C.m i∈A.image D.t
  have good (i) (im : i∈P) (g : safe i) : C.light i := by
    obtain ⟨x,xa,eq⟩:=Finset.mem_image.mp g
    intro j jm k km ji ki
    apply C.injP jm km
    have jx:=uniq xa (pa (C.taggedP j jm)) (show C.p j∈near (D.t x) from eq ▸ ji)
    have kx:=uniq xa (pa (C.taggedP k km)) (show C.p k∈near (D.t x) from eq ▸ ki)
    exact jx.trans kx.symm
  have bad {i j} (im : i∈P) (jm : j∈P) (bi : ¬safe i) (bj : ¬safe j) : i=j :=
    C.injM im jm (Finset.card_le_one.mp rare _
      (Finset.mem_sdiff.mpr ⟨mb (C.taggedM i im),bi⟩) _ (Finset.mem_sdiff.mpr ⟨mb (C.taggedM j jm),bj⟩))
  have scan {i j} (im : i∈P) (jm : j∈P) (g : safe j) (ij : C.arc i j) : C.m j=D.t (C.p i) := by
    obtain ⟨x,xa,eq⟩:=Finset.mem_image.mp g
    have same:=uniq xa (pa (C.taggedP i im)) (show C.p i∈near (D.t x) from eq ▸ ij)
    exact eq.symm.trans (congrArg D.t same.symm)
  have pairedNeighbors : ∀i∈P,∀j∈P,∀k∈P,C.recip i j → C.recip i k → j=k := by
    intro i im j jm k km ij ik
    by_cases gi : safe i
    · exact good i im gi j jm k km ij.2.2 ik.2.2
    · have gj : safe j:=by by_contra bj; exact ij.1 (bad im jm gi bj)
      have gk : safe k:=by by_contra bk; exact ik.1 (bad im km gi bk)
      exact C.injM jm km ((scan im jm gj ij.2.1).trans (scan im km gk ik.2.1).symm)
  obtain ⟨L,li,R,ri,il,ir,apart,count,support⟩:=C.guardedCut safe good pairedNeighbors
    (fun i im j jm ij => by by_cases gi : safe i; exact Or.inl gi; exact Or.inr (by by_contra gj; exact ij.1 (bad im jm gi gj)))
  let E:=inactiveOwners K f c
  let F:=unpairedVertices K f (!c)
  have fs : F⊆sameColor c := by
    intro u um
    have u0 : u∈A \ P:=by simpa only [F,unpairedVertices,Bool.not_not] using um
    exact mem_sameColor.mpr (coreMem.mp (Finset.mem_sdiff.mp u0).1).1
  have ep : ∀i∈L,∀u∈E,C.p i∉near u := by
    intro i im u um h
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp um).2 h (C.taggedP i (li im))
  have fp : ∀j∈R,∀u∈F,C.m j∉near u := by
    intro j jm u um yu
    obtain ⟨sj,i,im,ij⟩:=support j jm
    have eq:=scan im (ri jm) sj ij
    have u0 : u∈A \ P:=by simpa only [F,unpairedVertices,Bool.not_not] using um
    have same:=uniq (pa (C.taggedP i im)) (Finset.mem_sdiff.mp u0).1
      (show u∈near (D.t (C.p i)) from eq ▸ (near_mem.mpr (near_mem.mp yu).symm : u∈near (C.m j)))
    exact (Finset.mem_sdiff.mp u0).2 (same ▸ C.taggedP i im)
  have bound:=C.budgetWith K ho pref li ri il ir apart E F
    (fun _ um => mem_sameColor.mpr (coreMem.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp um).1).1).1) fs ep fp
  change L.card+R.card+2≤(paired f).card+(activeOwners K f c).card+(F \ F).card at bound
  rw [Finset.sdiff_self,Finset.card_empty] at bound
  have lim:=(Finset.card_le_card costs).trans rare
  rw [taggedCount ho c] at count
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.partialTangentImpossible
