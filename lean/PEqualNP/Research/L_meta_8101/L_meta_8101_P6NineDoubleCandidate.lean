import PEqualNP.Research.L_meta_8101.L_meta_8101_P6NineDoubleSigns
namespace Cached8101.NineDouble
open SixCore (core coreMem taggedInCore)
open Restricted
open PeerSix (pull pullMem pullCard)
attribute [local irreducible] core vertices near omissions label PeerSix.pull
set_option maxHeartbeats 1200000
theorem diagram (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {c} (k : (paired f).card=8) (a : (core K.A K.B c).card=9)
    (b : (core K.A K.B (!c)).card=8) (two : (pureSigns K f (!c)).card=2) : Nonempty Diagram := by
  classical
  obtain ⟨C⟩ := codes K ho k a two
  have pool := poolSizeBound K ho pref c
  obtain ⟨F⟩ := nineFour K ho pref a (by omega)
  have sz : (core K.A K.B c \ tagged f c).card=1 := by rw [Finset.card_sdiff_of_subset (taggedInCore ho pref c),a,taggedCount ho,k]
  obtain ⟨u,un⟩ := Finset.card_eq_one.mp sz
  have um : u∈core K.A K.B c \ tagged f c := un ▸ Finset.mem_singleton_self _
  let bit (v : V) (i : Fin 5) := decide (v∈vertices K.A K.B (label C u (first i)))
  obtain ⟨I⟩ := NineAxes.axes K ho pref k a bit
  let hold (i : A) := pull I.p (vertices K.A K.B (label C u i))
  let adj (m : M) := pull I.p (near (NineAxes.line I m))
  let miss (i : A) := pull I.p (omissions K (!c) (label C u i))
  have pnt (p) := taggedInCore ho pref (!c) (I.pt p)
  have lm (p : P) : NineAxes.line I (mate p)=I.m p := NineAxes.lm I p
  have lineU : NineAxes.line I 8=u := (NineAxes.lu I).trans (NineAxes.uEq I um).symm
  have slots (p : P) : ((positions K.A K.B (I.p p)).erase (f (I.p p))).card≤3 := by
    have w := positions_card K.disjoint K.width (I.p p)
    have e := Finset.card_erase_add_one (show f (I.p p)∈positions K.A K.B (I.p p) from mem_positions.mpr (ho _).1)
    omega
  refine ⟨⟨adj,hold,miss,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro m
    exact (pullCard I.injP (fun _ h => pullMem.mp h)).trans_eq (nearFive _)
  · intro m l ne
    have sub : ((adj m ∩ adj l).image I.p)⊆near (NineAxes.line I m) ∩ near (NineAxes.line I l) := by
      intro v vm; obtain ⟨q,qm,rfl⟩ := Finset.mem_image.mp vm
      exact Finset.mem_inter.mpr ⟨pullMem.mp (Finset.mem_inter.mp qm).1,pullMem.mp (Finset.mem_inter.mp qm).2⟩
    simpa only [Finset.card_image_of_injective _ I.injP] using (Finset.card_le_card sub).trans (commonSmall _ _ ((NineAxes.inj I ho).ne ne))
  · intro i hi
    let z : Fin 3 := ⟨i.val-3,by have := i.isLt; omega⟩
    have zi : freeIx z=i := Fin.ext (by change i.val-3+3=i.val; omega)
    have id : label C u i=C.z z := zi ▸ lz C u z
    have poolZ : C.z z∈activePool K f c := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨C.free z,C.other z⟩)
    have cap := F.wide _ poolZ
    have width : 2≤(sector K (!(!c)) (label C u i)).card := by rw [Bool.not_not,id]; omega
    exact (pullCard I.injP (fun _ h => pullMem.mp h)).trans (doubleOmitCap K width)
  · have bound := nineFourOwnerMass K ho pref F
    rw [un,Finset.sum_singleton,k] at bound
    apply (pullCard I.injP (B:=coreClients K f (!c) u) ?_).trans (by omega)
    intro p hp
    exact Finset.mem_filter.mpr ⟨pnt p,lu C u ▸ pullMem.mp hp⟩
  · intro p
    obtain ⟨s,sj,_,ph⟩ := corePureSign K ho (pnt p)
    let i := C.j.symm ⟨s,sj⟩
    have id := (lj C u i).trans (congrArg Subtype.val (C.j.apply_symm_apply ⟨s,sj⟩))
    have yes : p∈hold (pureIx i) := pullMem.mpr (id ▸ (Finset.mem_inter.mp ph).1)
    have choices : i=0 ∨ i=1 := by have := i.isLt; omega
    rcases choices with e|e
    · rw [e] at yes; exact .inl yes
    · rw [e] at yes; exact .inr yes
  · intro p
    let X := (Finset.univ : Finset A).filter fun i => p∈hold i
    have sub : X.image (label C u)⊆(positions K.A K.B (I.p p)).erase (f (I.p p)) := by
      intro s sm
      obtain ⟨i,im,rfl⟩ := Finset.mem_image.mp sm
      exact Finset.mem_erase.mpr ⟨distinct C um (I.pt p) i,mem_positions.mpr (pullMem.mp (Finset.mem_filter.mp im).2)⟩
    simpa only [Finset.card_image_of_injective _ (inj C u)] using (Finset.card_le_card sub).trans (slots p)
  · apply NineAxes.lex I (fun i => hold (first i))
    intro p i
    simp only [bit,hold,decide_eq_true_eq,pullMem]
  · intro p q ne
    have mc := mem_sameColor.mp (Finset.mem_filter.mp (I.mt p)).1
    obtain ⟨s,sp,om⟩ := localOmission K (coreMem.mp (pnt p)).1 (pnt q) (I.injP.ne ne.symm)
    by_cases ownS : s=f (I.p p)
    · exact .inl (pullMem.mpr (lm p ▸ omissionPencil (by simpa only [Bool.not_not] using mc) (ownS ▸ I.same p ▸ (ho _).1) om))
    have dest := backupSignDestination K ho pref (coreMem.mp (pnt p)).1 (mem_positions.mp sp) ownS
    simp only [unpairedCoreSigns,Bool.not_not,un] at dest
    obtain ⟨i,id⟩ := index C u dest
    refine .inr ⟨i,pullMem.mpr (id ▸ mem_positions.mp sp),fun h => omissionAbsent om (id ▸ pullMem.mp h),?_⟩
    split
    · trivial
    · split
      · rename_i mid
        have eq : i=2 := Fin.ext mid
        have ownU : f u=s := by simpa only [eq,lu] using id
        have uc := (coreMem.mp (Finset.mem_sdiff.mp um).1).1
        exact pullMem.mpr (lineU ▸ omissionPencil (by simpa only [Bool.not_not] using uc) (ownU ▸ (ho u).1) om)
      · exact pullMem.mpr (id ▸ om)
  · intro p
    have pc := (coreMem.mp (pnt p)).1
    have mc := mem_sameColor.mp (Finset.mem_filter.mp (I.mt p)).1
    have mh : I.m p∈vertices K.A K.B (f (I.p p)) := I.same p ▸ (ho _).1
    obtain ⟨s,sm,ph,loc⟩ := localizedOwnerDestination K ho pref pc (by simpa only [Bool.not_not] using mc) mh
    have dest := (Finset.mem_filter.mp sm).1
    simp only [unpairedCoreSigns,Bool.not_not,un] at dest
    obtain ⟨i,id⟩ := index C u dest
    refine ⟨i,pullMem.mpr (id ▸ (Finset.mem_inter.mp ph).1),?_⟩
    intro q qp qh
    exact pullMem.mpr (lm p ▸ loc (Finset.mem_erase.mpr ⟨I.injP.ne qp,Finset.mem_inter.mpr ⟨id ▸ pullMem.mp qh,mem_sameColor.mpr (coreMem.mp (pnt q)).1⟩⟩))
end Cached8101.NineDouble
#print axioms Cached8101.NineDouble.diagram
