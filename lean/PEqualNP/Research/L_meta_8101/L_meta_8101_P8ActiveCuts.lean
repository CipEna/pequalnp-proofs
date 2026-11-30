import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Reciprocal
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns unusedSigns
set_option maxHeartbeats 650000
noncomputable def inactiveOwners (K : Candidate) (f : V→OperandId 20) (c : Bool) :=
  (unpairedVertices K f c).filter (fun u => Disjoint (near u) (tagged f c))
noncomputable def activeOwners (K : Candidate) (f : V→OperandId 20) (c : Bool) :=
  unpairedVertices K f c \ inactiveOwners K f c
namespace Chart
variable {f : V→OperandId 20} {c : Bool} {I : Finset V}
theorem demandsWith (K : Candidate) (C : Chart f c I)
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {L R : Finset V}
    (li : L⊆I) (ri : R⊆I) (ind : ∀i∈L,∀j∈L,¬C.recip i j)
    (apart : ∀i∈L,∀j∈R,¬C.arc i j) :
    ∀(E : Finset V), E⊆sameColor (!c) → (∀i∈L,∀u∈E,C.p i∉near u) →
    ∃S⊆freeFor K f c ∪ (unpairedVertices K f c \ E).image f, S.card=L.card ∧
      ∀s∈S,(∃i∈L,C.p i∈vertices K.A K.B s) ∧ Disjoint (vertices K.A K.B s) (R.image C.m) := by
  classical
  intro E es ea
  let T := L.image C.p
  let Z := R.image C.m ∪ E
  have ts : T⊆tagged f c := Finset.image_subset_iff.mpr (fun i im => C.taggedP i (li im))
  have zs : Z⊆sameColor (!c) := Finset.union_subset (Finset.image_subset_iff.mpr (fun i im => (Finset.mem_filter.mp (C.taggedM i (ri im))).1)) es
  have emptyCross : ∀q∈T,∀y∈Z,q∉near y := by
    intro q qm y ym
    obtain ⟨i,im,rfl⟩ := Finset.mem_image.mp qm
    rcases Finset.mem_union.mp ym with yr|ye
    · obtain ⟨j,jm,rfl⟩:=Finset.mem_image.mp yr
      exact apart i im j jm
    · exact ea i im y ye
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
  have allowed (i) (im : i∈L) : s i∈freeFor K f c ∪ (unpairedVertices K f c \ E).image f := by
    obtain ⟨src,dis⟩:=Finset.mem_filter.mp (h i im).1
    rcases Finset.mem_union.mp src with fr|owner
    · exact Finset.mem_union_left _ fr
    · obtain ⟨u,um,us⟩:=Finset.mem_image.mp owner
      have ne : u∉E:=fun ue => Finset.disjoint_left.mp dis (us ▸ (ho u).1) (Finset.mem_union_right _ ue)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u,Finset.mem_sdiff.mpr ⟨um,ne⟩,us⟩)
  refine ⟨L.image s,Finset.image_subset_iff.mpr allowed,
    Finset.card_image_of_injOn inj,?_⟩
  intro j jm
  obtain ⟨i,im,rfl⟩:=Finset.mem_image.mp jm
  exact ⟨⟨i,im,(h i im).2.1⟩,Finset.disjoint_left.mpr (fun x hx xr => Finset.disjoint_left.mp (Finset.mem_filter.mp (h i im).1).2 hx (Finset.mem_union_left _ xr))⟩

theorem activeCut (K : Candidate) (C : Chart f c I)
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {L R : Finset V}
    (li : L⊆I) (ri : R⊆I) (il : ∀i∈L,∀j∈L,¬C.recip i j)
    (ir : ∀i∈R,∀j∈R,¬C.recip i j) (apart : ∀i∈L,∀j∈R,¬C.arc i j) :
    L.card+R.card+2≤(paired f).card+(activeOwners K f c).card+(activeOwners K f (!c)).card := by
  classical
  have shore {d} : inactiveOwners K f d⊆sameColor (!d) :=
    fun _ h => mem_sameColor.mpr (coreMem.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1).1
  have misses {d p} (pt : p∈tagged f d) : ∀u∈inactiveOwners K f d,p∉near u :=
    fun u um h => Finset.disjoint_left.mp (Finset.mem_filter.mp um).2 h pt
  obtain ⟨X,xS,xC,xa⟩ := C.demandsWith K ho pref li ri il apart _ shore (fun i im => misses (C.taggedP i (li im)))
  obtain ⟨Y,yS,yC,ya⟩ := C.flip.demandsWith K ho pref ri li
    (fun i im j jm h => ir i im j jm (C.flipMutual.mp h))
    (fun i im j jm h => apart j jm i im (C.flipArc.mp h)) _ shore (fun i im => misses (C.taggedM i (ri im)))
  have dis : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro s sx sy
    obtain ⟨i,im,hit⟩ := (xa s sx).1
    exact Finset.disjoint_left.mp (ya s sy).2 hit (Finset.mem_image_of_mem C.p im)
  let U:=unusedSigns f
  let P:=(activeOwners K f c).image f
  let M:=(activeOwners K f (!c)).image f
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
  have ps : P.card≤(activeOwners K f c).card := Finset.card_image_le
  have ms : M.card≤(activeOwners K f (!c)).card := Finset.card_image_le
  have u : U.card+2=(paired f).card := by unfold U unusedSigns; exact sharedUnusedCount ho
  rw [Finset.card_union_of_disjoint dis,xC,yC] at h
  omega
theorem chooseCut (C : Chart f c I)
    (matching : ∀i∈I,∀j∈I,∀k∈I,C.recip i j → C.recip i k → j=k)
    (easy : ∀i∈I,∀j∈I,C.recip i j → C.light i ∨ C.light j) :
    ∃L⊆I,∃R⊆I,(∀i∈L,∀j∈L,¬C.recip i j) ∧ (∀i∈R,∀j∈R,¬C.recip i j) ∧
      (∀i∈L,∀j∈R,¬C.arc i j) ∧ I.card≤L.card+R.card := by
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
  exact ⟨L,li,R,ri,il,ir,apart,by omega⟩

end Chart
end Cached8101.Cross
#print axioms Cached8101.Cross.Chart.activeCut
#print axioms Cached8101.Cross.Chart.chooseCut
