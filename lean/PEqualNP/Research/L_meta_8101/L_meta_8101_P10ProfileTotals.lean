import PEqualNP.Research.L_meta_8101.L_meta_8101_P10FullRectangles
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10ProfileCounts
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
open Restricted (omissions omissionPencil omissionAbsent)
open ProfileRoute (h v)
attribute [local irreducible] core near vertices pureSigns omissions
set_option maxHeartbeats 750000
theorem sumParts {α : Type} [AddCommMonoid α] (K : Candidate) (f : V→OperandId 20) (c) (g : OperandId 20→α) :
    (∑s∈labelsAll K f c,g s)=(∑s∈pureSigns K f c,g s)+(∑s∈mixed K f c,g s)+∑s∈unpairedCoreSigns K f c,g s := by
  classical
  have dis : Disjoint (freeFor K f c) (unpairedCoreSigns K f c):=by
    apply Finset.disjoint_left.mpr; intro s sf se
    obtain ⟨u,_,us⟩:=Finset.mem_image.mp se
    exact memUnused.mp (Finset.mem_sdiff.mp sf).1 u us
  have parts:=Finset.sum_sdiff (f:=g) (pureSubsetFree (K:=K) (f:=f) (c:=c))
  unfold labelsAll; rw [Finset.sum_union dis,←parts,add_comm (∑ _∈_,_) (∑ _∈_,_)]; rfl

theorem pureNeeds (K : Candidate) {f : V→OperandId 20} (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f) (c) :
    (tagged f c).card≤∑s∈pureSigns K f c,h K f c s ∧
    (fringe K f c).card≤∑s∈pureSigns K f c,v K f c s := by
  have cover (T : Finset V) (inC : T⊆core K.A K.B c) :
      T.card≤∑s∈pureSigns K f c,(T∩vertices K.A K.B s).card:=by
    have incl : T⊆(pureSigns K f c).biUnion (fun s => T∩vertices K.A K.B s):=by
      intro p pt; obtain ⟨s,sp,_,hs⟩:=corePureSign K ho (inC pt)
      exact Finset.mem_biUnion.mpr ⟨s,sp,Finset.mem_inter.mpr ⟨pt,(Finset.mem_inter.mp hs).1⟩⟩
    exact (Finset.card_le_card incl).trans Finset.card_biUnion_le
  exact ⟨cover _ (taggedInCore ho pref c),cover _ Finset.sdiff_subset⟩

theorem omissionBudget (K : Candidate) {f : V→OperandId 20} (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f) (c s) :
    h K f c s+v K f c s+(omissions K c s).card≤(core K.A K.B c).card := by
  rw [ProfileRoute.wholeHeld ho pref]
  let T:=core K.A K.B c∩vertices K.A K.B s
  have dis : Disjoint T (omissions K c s):=Finset.disjoint_left.mpr (fun _ hp op => omissionAbsent op (Finset.mem_inter.mp hp).2)
  have om : omissions K c s⊆core K.A K.B c:=by unfold omissions; exact Finset.filter_subset _ _
  exact (Finset.card_union_of_disjoint dis).symm.le.trans (Finset.card_le_card (Finset.union_subset Finset.inter_subset_left om))

theorem ownerOmitBudget (K : Candidate) {f : V→OperandId 20} (ho : ∀p,Owns K.A K.B p (f p)) (c) :
    (∑s∈unpairedCoreSigns K f c,(omissions K c s).card)≤edges (core K.A K.B c) (fringe K f (!c)) := by
  classical
  let F:=fringe K f (!c)
  have color (u) (um : u∈F) : Cached8101.color u=(!c):=(coreMem.mp (Finset.mem_sdiff.mp um).1).1
  have inj : Set.InjOn f ↑F:=fun u um t tm eq => sameOwnerInjective ho ((color u um).trans (color t tm).symm) eq
  change (∑s∈F.image f,(omissions K c s).card)≤_
  rw [Finset.sum_image inj]
  apply Finset.sum_le_sum; intro u um
  have om : omissions K c (f u)⊆core K.A K.B c:=by unfold omissions; exact Finset.filter_subset _ _
  exact (Finset.card_le_card (Finset.subset_inter (omissionPencil (color u um) (ho u).1) om)).trans (intersections _ _).le

theorem ownerOmitPoint (K : Candidate) {f : V→OperandId 20} (ho : ∀p,Owns K.A K.B p (f p)) (c) {d}
    (cap : ∀y∈core K.A K.B (!c),degree (core K.A K.B c) y≤d) {s} (extra : s∈unpairedCoreSigns K f c) :
    (omissions K c s).card≤d := by
  obtain ⟨u,um,rfl⟩:=Finset.mem_image.mp extra
  have uc:=(Finset.mem_sdiff.mp um).1
  have om : omissions K c (f u)⊆core K.A K.B c:=by unfold omissions; exact Finset.filter_subset _ _
  exact ((Finset.card_le_card (Finset.subset_inter (omissionPencil (coreMem.mp uc).1 (ho u).1) om)).trans (intersections _ _).le).trans (cap _ uc)
end Cached8101.Cross
#print axioms Cached8101.Cross.ownerOmitBudget
