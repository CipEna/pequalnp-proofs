import PEqualNP.Research.L_meta_8101.L_meta_8101_P6LowRows
namespace Cached8101.NineLow
open SixCore (core coreMem taggedInCore)
open Restricted
open PeerSix (pull pullMem pullCard)
attribute [local irreducible] core vertices near omissions label vertex PeerSix.pull
set_option maxHeartbeats 1400000
theorem diagram (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {c k} (sk : (paired f).card=k) (lo : 6≤k) (hi : k≤7)
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=8)
    (two : (pureSigns K f (!c)).card=2) : Nonempty (Diagram k) := by
  classical
  obtain ⟨C⟩ := codes K ho pref sk lo hi a two
  obtain ⟨I⟩ := rows C ho pref sk b
  have pool := poolSizeBound K ho pref c
  obtain ⟨F⟩ := nineFour K ho pref a (by omega)
  let hold (i : A) := pull I.p (vertices K.A K.B (label C i))
  let adj (m : M) := pull I.p (near (vertex I m))
  let miss (i : A) := pull I.p (omissions K (!c) (label C i))
  let ownMiss (p : P) := pull I.p (omissions K (!c) (f (I.p p)))
  have slots (p : P) : ((positions K.A K.B (I.p p)).erase (f (I.p p))).card≤3 := by
    have w := positions_card K.disjoint K.width (I.p p)
    have e := Finset.card_erase_add_one (show f (I.p p)∈positions K.A K.B (I.p p) from mem_positions.mpr (ho _).1)
    omega
  refine ⟨⟨adj,hold,miss,ownMiss,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro p extra
    have ps : I.p p∈core K.A K.B (!c) \ tagged f (!c) := Finset.mem_sdiff.mpr ⟨I.point p,I.extra p extra⟩
    have active : f (I.p p)∈activePool K f c := Finset.mem_union_right _ (Finset.mem_image_of_mem f ps)
    have w := F.wide _ active
    have wide : 2≤(sector K (!(!c)) (f (I.p p))).card := by rw [Bool.not_not]; omega
    exact (pullCard I.injP (fun _ h => pullMem.mp h)).trans (doubleOmitCap K wide)
  · intro m
    exact (pullCard I.injP (fun _ h => pullMem.mp h)).trans_eq (nearFive _)
  · intro m l ne
    have sub : ((adj m ∩ adj l).image I.p)⊆near (vertex I m) ∩ near (vertex I l) := by
      intro v vm; obtain ⟨q,qm,rfl⟩ := Finset.mem_image.mp vm
      exact Finset.mem_inter.mpr ⟨pullMem.mp (Finset.mem_inter.mp qm).1,pullMem.mp (Finset.mem_inter.mp qm).2⟩
    simpa only [Finset.card_image_of_injective _ I.injP] using (Finset.card_le_card sub).trans (commonSmall _ _ ((vinj I ho).ne ne))
  · intro i wideIx
    let z : Fin (k-5) := ⟨i.val-cut k,by have := i.isLt; unfold cut at *; omega⟩
    have zi : freeIx C z=i := Fin.ext (by change i.val-cut k+cut k=i.val; omega)
    have id : label C i=C.z z := zi ▸ lz C z
    have poolZ : C.z z∈activePool K f c := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨C.free z,C.other z⟩)
    have cap := F.wide _ poolZ
    have width : 2≤(sector K (!(!c)) (label C i)).card := by rw [Bool.not_not,id]; omega
    exact (pullCard I.injP (fun _ h => pullMem.mp h)).trans (doubleOmitCap K width)
  · intro i firstIx bound
    let j : Fin (9-k) := ⟨i.val-2,by unfold cut at bound; omega⟩
    have ji : ownIx C j=i := Fin.ext (by change i.val-2+2=i.val; omega)
    have id : label C i=f (C.w j).val := ji ▸ lu C j
    apply (pullCard I.injP (B:=coreClients K f (!c) (C.w j).val) ?_).trans (nineFourIndividual K ho pref a F (Finset.mem_sdiff.mp (C.w j).property).1)
    intro p hp
    exact Finset.mem_filter.mpr ⟨I.point p,id ▸ pullMem.mp hp⟩
  · intro p
    obtain ⟨s,sj,_,ph⟩ := corePureSign K ho (I.point p)
    let i := C.j.symm ⟨s,sj⟩
    have id := (lj C i).trans (congrArg Subtype.val (C.j.apply_symm_apply ⟨s,sj⟩))
    have yes : p∈hold (pureIx i) := pullMem.mpr (id ▸ (Finset.mem_inter.mp ph).1)
    have eq : i=0 ∨ i=1 := by have := i.isLt; omega
    rcases eq with e|e
    · rw [e] at yes; exact .inl yes
    · rw [e] at yes; exact .inr yes
  · intro p
    let X := (Finset.univ : Finset A).filter fun i => p∈hold i
    have sub : X.image (label C)⊆(positions K.A K.B (I.p p)).erase (f (I.p p)) := by
      intro s sm
      obtain ⟨i,im,rfl⟩ := Finset.mem_image.mp sm
      exact Finset.mem_erase.mpr ⟨distinct C (coreMem.mp (I.point p)).1 i,mem_positions.mpr (pullMem.mp (Finset.mem_filter.mp im).2)⟩
    simpa only [Finset.card_image_of_injective _ (inj C ho)] using (Finset.card_le_card sub).trans (slots p)
  · intro p h8 hk u same yes
    let r : P := ⟨p.val+1,h8⟩
    let bits (q : P) := bit C (I.p q)
    have eq (v i) : bits v i=true ↔ v∈hold (first i) := by simp only [bits,bit,decide_eq_true_eq,hold,pullMem]
    have ord : PeerSix.score (bits p)≤PeerSix.score (bits r) := I.order (a:=⟨p.val,by omega⟩) (b:=⟨p.val+1,hk⟩) (by change p.val≤p.val+1; omega)
    apply (eq p u).mp
    apply PeerSix.sortSound (bits p) (bits r) u ord _ ((eq r u).mpr yes)
    intro j ju
    have e := (eq p j).trans ((same j ju).trans (eq r j).symm)
    cases x : bits p j <;> cases y : bits r j <;> simp_all only [Bool.false_eq_true,iff_false,iff_true,not_true_eq_false]
  · intro p q ne
    obtain ⟨s,sp,om⟩ := localOmission K (coreMem.mp (I.point p)).1 (I.point q) (I.injP.ne ne.symm)
    by_cases ownS : s=f (I.p p)
    · apply Or.inl
      split
      · rename_i hp
        have mc := mem_sameColor.mp (Finset.mem_filter.mp (I.mt ⟨p.val,hp⟩)).1
        exact pullMem.mpr (lm I p hp ▸ omissionPencil (by simpa only [Bool.not_not] using mc) (ownS ▸ I.partner ⟨p.val,hp⟩ ▸ (ho _).1) om)
      · exact pullMem.mpr (ownS ▸ om)
    have dest := backupSignDestination K ho pref (coreMem.mp (I.point p)).1 (mem_positions.mp sp) ownS
    simp only [unpairedCoreSigns,Bool.not_not] at dest
    obtain ⟨i,id⟩ := index C dest
    refine .inr ⟨i,pullMem.mpr (id ▸ mem_positions.mp sp),fun h => omissionAbsent om (id ▸ pullMem.mp h),?_⟩
    split
    · trivial
    · rename_i low
      split
      · rename_i bound
        let j : Fin (9-k) := ⟨i.val-2,by unfold cut at bound; omega⟩
        have ji : ownIx C j=i := Fin.ext (by change i.val-2+2=i.val; omega)
        have ownU : f (C.w j).val=s := (lu C j).symm.trans (ji ▸ id)
        have uc := (coreMem.mp (Finset.mem_sdiff.mp (C.w j).property).1).1
        have inc := omissionPencil (by simpa only [Bool.not_not] using uc : color (C.w j).val=(!(!c))) (ownU ▸ (ho _).1) om
        exact pullMem.mpr (ji ▸ lw I j ▸ inc)
      · exact pullMem.mpr (id ▸ om)
  · intro p hp
    have pc := (coreMem.mp (I.point p)).1
    have mc := mem_sameColor.mp (Finset.mem_filter.mp (I.mt ⟨p.val,hp⟩)).1
    have mh : I.m ⟨p.val,hp⟩∈vertices K.A K.B (f (I.p p)) := I.partner ⟨p.val,hp⟩ ▸ (ho _).1
    obtain ⟨s,sm,ph,loc⟩ := localizedOwnerDestination K ho pref pc (by simpa only [Bool.not_not] using mc) mh
    have dest := (Finset.mem_filter.mp sm).1
    simp only [unpairedCoreSigns,Bool.not_not] at dest
    obtain ⟨i,id⟩ := index C dest
    refine ⟨i,pullMem.mpr (id ▸ (Finset.mem_inter.mp ph).1),?_⟩
    intro q qp qh
    exact pullMem.mpr (lm I p hp ▸ loc (Finset.mem_erase.mpr ⟨I.injP.ne qp,Finset.mem_inter.mpr ⟨id ▸ pullMem.mp qh,mem_sameColor.mpr (coreMem.mp (I.point q)).1⟩⟩))
end Cached8101.NineLow
#print axioms Cached8101.NineLow.diagram
