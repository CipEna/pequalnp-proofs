import PEqualNP.Research.L_meta_8101.L_meta_8101_P8GuardBudget
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns unusedSigns
set_option maxHeartbeats 700000

/-- An arbitrary subfamily of actual shared signs, indexed without making
any identification between the point and line coordinates. -/
structure Chart (f : V→OperandId 20) (c : Bool) (I : Finset V) where
  p : V→V
  m : V→V
  taggedP : ∀i∈I,p i∈tagged f c
  taggedM : ∀i∈I,m i∈tagged f (!c)
  eqOwner : ∀i∈I,f (m i)=f (p i)
  injP : Set.InjOn p ↑I
  injM : Set.InjOn m ↑I

theorem tagsChart (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (c) : Nonempty (Chart f c (tagged f c)) := by
  classical
  have ex (p : V) : ∃m, p∈tagged f c → m∈tagged f (!c) ∧ f m=f p := by
    by_cases pt : p∈tagged f c
    · obtain ⟨m,mc,mp,_⟩:=tagPartner ho pt
      exact ⟨m,fun _ => ⟨Finset.mem_filter.mpr ⟨mem_sameColor.mpr mc,mp ▸ (Finset.mem_filter.mp pt).2⟩,mp⟩⟩
    · exact ⟨p,fun h => (pt h).elim⟩
  choose m h using ex
  refine ⟨⟨id,m,fun _ hi => hi,fun i hi => (h i hi).1,fun i hi => (h i hi).2,fun _ _ _ _ eq => eq,?_⟩⟩
  intro i it j jt eq
  have col {v} (t : v∈tagged f c) := mem_sameColor.mp (Finset.mem_filter.mp t).1
  exact sameOwnerInjective ho ((col it).trans (col jt).symm)
    ((h i it).2.symm.trans ((congrArg f eq).trans (h j jt).2))

namespace Chart
variable {f : V→OperandId 20} {c : Bool} {I : Finset V}
def arc (C : Chart f c I) (i j : V) := C.p i∈near (C.m j)
def recip (C : Chart f c I) (i j : V) := i≠j ∧ C.arc i j ∧ C.arc j i
theorem mutualSymm (C : Chart f c I) {i j} (h : C.recip i j) : C.recip j i := ⟨h.1.symm,h.2.2,h.2.1⟩
def flip (C : Chart f c I) : Chart f (!c) I where
  p:=C.m
  m:=C.p
  taggedP:=C.taggedM
  taggedM:=by simpa only [Bool.not_not] using C.taggedP
  eqOwner:=fun i hi => (C.eqOwner i hi).symm
  injP:=C.injM
  injM:=C.injP
theorem flipArc (C : Chart f c I) {i j} : C.flip.arc i j ↔ C.arc j i :=
  ⟨fun h => near_mem.mpr (near_mem.mp h).symm,fun h => near_mem.mpr (near_mem.mp h).symm⟩
theorem flipMutual (C : Chart f c I) {i j} : C.flip.recip i j ↔ C.recip i j :=
  ⟨fun h => ⟨h.1,C.flipArc.mp h.2.2,C.flipArc.mp h.2.1⟩,fun h => ⟨h.1,C.flipArc.mpr h.2.2,C.flipArc.mpr h.2.1⟩⟩

/-- An independent selection of demands on one shore needs a different
backup sign for each index. Every sign avoids the whole opposite set. -/
theorem demands (K : Candidate) (C : Chart f c I)
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {L R : Finset V}
    (li : L⊆I) (ri : R⊆I) (ind : ∀i∈L,∀j∈L,¬C.recip i j)
    (apart : ∀i∈L,∀j∈R,¬C.arc i j) :
    ∃S⊆freeFor K f c ∪ unpairedCoreSigns K f c, S.card=L.card ∧
      ∀s∈S,(∃i∈L,C.p i∈vertices K.A K.B s) ∧ Disjoint (vertices K.A K.B s) (R.image C.m) := by
  classical
  let T := L.image C.p
  let Z := R.image C.m
  have ts : T⊆tagged f c := Finset.image_subset_iff.mpr (fun i im => C.taggedP i (li im))
  have zs : Z⊆sameColor (!c) := Finset.image_subset_iff.mpr (fun i im => (Finset.mem_filter.mp (C.taggedM i (ri im))).1)
  have emptyCross : ∀q∈T,∀y∈Z,q∉near y := by
    intro q qm y ym
    obtain ⟨i,im,rfl⟩ := Finset.mem_image.mp qm
    obtain ⟨j,jm,rfl⟩ := Finset.mem_image.mp ym
    exact apart i im j jm
  have ex (i : V) : ∃s, i∈L → s∈eligible K f c Z ∧ C.p i∈vertices K.A K.B s ∧
      ∀j∈L,C.p j∈vertices K.A K.B s → j≠i → C.arc j i := by
    by_cases im : i∈L
    · obtain ⟨s,sm,hit,m,mt,mp,all⟩ := exposedWitness K ho pref ts zs emptyCross (Finset.mem_image_of_mem C.p im)
      have col : color m=color (C.m i) := (mem_sameColor.mp (Finset.mem_filter.mp mt).1).trans
        (mem_sameColor.mp (Finset.mem_filter.mp (C.taggedM i (li im))).1).symm
      have same := sameOwnerInjective ho col (mp.trans (C.eqOwner i (li im)).symm)
      refine ⟨s,fun _ => ⟨sm,hit,fun j jm hj ne => ?_⟩⟩
      change C.p j∈near (C.m i)
      exact same ▸ all (C.p j) (Finset.mem_image_of_mem C.p jm) hj (fun h => ne (C.injP (li jm) (li im) h))
    · exact ⟨(0,false),fun h => (im h).elim⟩
  choose s h using ex
  have inj : Set.InjOn s ↑L := by
    intro i im j jm eq
    by_contra ne
    exact ind i im j jm ⟨ne,(h j jm).2.2 i im (eq ▸ (h i im).2.1) ne,
      (h i im).2.2 j jm (eq ▸ (h j jm).2.1) (Ne.symm ne)⟩
  refine ⟨L.image s,Finset.image_subset_iff.mpr (fun i im => (Finset.mem_filter.mp (h i im).1).1),
    Finset.card_image_of_injOn inj,?_⟩
  intro j jm
  obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp jm
  exact ⟨⟨i,im,(h i im).2.1⟩,(Finset.mem_filter.mp (h i im).1).2⟩

theorem cutBudget (K : Candidate) (C : Chart f c I)
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {L R : Finset V}
    (li : L⊆I) (ri : R⊆I) (il : ∀i∈L,∀j∈L,¬C.recip i j)
    (ir : ∀i∈R,∀j∈R,¬C.recip i j) (apart : ∀i∈L,∀j∈R,¬C.arc i j) :
    L.card+R.card+(paired f).card+2≤(core K.A K.B c).card+(core K.A K.B (!c)).card := by
  classical
  obtain ⟨X,xS,xC,xa⟩ := C.demands K ho pref li ri il apart
  obtain ⟨Y,yS,yC,ya⟩ := C.flip.demands K ho pref ri li
    (fun i im j jm h => ir i im j jm (C.flipMutual.mp h))
    (fun i im j jm h => apart j jm i im (C.flipArc.mp h))
  have dis : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro s sx sy
    obtain ⟨i,im,hit⟩ := (xa s sx).1
    exact Finset.disjoint_left.mp (ya s sy).2 hit (Finset.mem_image_of_mem C.p im)
  let U:=unusedSigns f
  let P:=unpairedCoreSigns K f c
  let M:=unpairedCoreSigns K f (!c)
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
  have ps : P.card≤(unpairedVertices K f c).card := Finset.card_image_le
  have ms : M.card≤(unpairedVertices K f (!c)).card := Finset.card_image_le
  have up := unpairedSize K ho pref c
  have um := unpairedSize K ho pref (!c)
  simp only [Bool.not_not] at um
  have u : U.card+2=(paired f).card := by unfold U unusedSigns; exact sharedUnusedCount ho
  rw [Finset.card_union_of_disjoint dis,xC,yC] at h
  omega
end Chart
end Cached8101.Cross
#print axioms Cached8101.Cross.Chart.cutBudget
