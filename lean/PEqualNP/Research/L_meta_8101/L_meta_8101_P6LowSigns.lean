import PEqualNP.Research.L_meta_8101.L_meta_8101_P6LowDiagram
import PEqualNP.Research.L_meta_8101.L_meta_8101_P6NineDoubleSigns
import PEqualNP.Research.L_meta_8101.L_meta_8101_P6SaturatedClients
namespace Cached8101.NineLow
open SixCore (core coreMem taggedInCore)
open Restricted
attribute [local irreducible] core vertices near
set_option maxHeartbeats 1500000
section
attribute [local irreducible] pureSigns unusedSigns freeFor tagged
structure Codes (K : Candidate) (f : V→OperandId 20) (c : Bool) (k : Nat) where
  lo : 6≤k
  hi : k≤7
  j : Fin 2 ≃ ↥(pureSigns K f (!c))
  w : Fin (9-k) ≃ ↥(core K.A K.B c \ tagged f c)
  z : Fin (k-5)→OperandId 20
  injZ : Function.Injective z
  free : ∀i,z i∈unusedSigns f
  other : ∀i,z i∉pureSigns K f (!c)
  allZ : ∀s∈freeFor K f (!c),s∉pureSigns K f (!c) → ∃i,z i=s
end

theorem codes (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c k} (sk : (paired f).card=k) (lo : 6≤k) (hi : k≤7) (a : (core K.A K.B c).card=9) (two : (pureSigns K f (!c)).card=2) :
    Nonempty (Codes K f c k) := by
  classical
  let H := pureSigns K f (!c)
  let G := freeFor K f (!c)
  let Q := G \ H
  let F := unusedSigns f \ H
  let U := core K.A K.B c \ tagged f c
  have sz : U.card=9-k := by change (core K.A K.B c \ tagged f c).card=_; rw [Finset.card_sdiff_of_subset (taggedInCore ho pref c),a,taggedCount ho,sk]
  have sub : Q⊆F := fun s sm => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp sm).1).1,(Finset.mem_sdiff.mp sm).2⟩
  have qh : H⊆G := pureSubsetFree
  have uh : H⊆unusedSigns f := fun _ sm => (Finset.mem_filter.mp sm).1
  have qc := Finset.card_sdiff_add_card_eq_card qh
  have fc := Finset.card_sdiff_add_card_eq_card uh
  have holes : (unusedSigns f).card+2=(paired f).card := sharedUnusedCount ho
  have split := freePartition K f (!c)
  simp only [Bool.not_not] at split
  obtain ⟨p,pd⟩ := Finset.card_pos.mp (show 0<(core K.A K.B c).card by omega)
  obtain ⟨s,sm,_,_⟩ := corePureSign K ho pd
  have pos := Finset.card_pos.mpr (show (pureSigns K f c).Nonempty from ⟨s,sm⟩)
  change Q.card+H.card=G.card at qc
  change F.card+H.card=(unusedSigns f).card at fc
  change H.card=2 at two
  change G.card+_=_ at split
  obtain ⟨Z,qz,zf,zc⟩ := Finset.exists_subsuperset_card_eq sub (show Q.card≤k-5 by omega) (show k-5≤F.card by omega)
  let Z3 : Fin (k-5) ≃ ↥Z := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using zc)).symm
  let J2 : Fin 2 ≃ ↥H := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using two)).symm
  exact ⟨⟨lo,hi,J2,(U.orderIsoOfFin sz).toEquiv,fun i => (Z3 i).val,fun _ _ e => Z3.injective (Subtype.ext e),fun i => (Finset.mem_sdiff.mp (zf (Z3 i).property)).1,
    fun i => (Finset.mem_sdiff.mp (zf (Z3 i).property)).2,fun s sf sp => ⟨Z3.symm ⟨s,qz (Finset.mem_sdiff.mpr ⟨sf,sp⟩)⟩,congrArg Subtype.val (Z3.apply_symm_apply _)⟩⟩⟩

variable {K : Candidate} {f : V→OperandId 20} {c} {k : Nat} (C : Codes K f c k)
def label (i : A) : OperandId 20 :=
  if h : i.val<2 then (C.j ⟨i.val,h⟩).val else if g : i.val<cut k then f (C.w ⟨i.val-2,by unfold cut at g; omega⟩).val
  else C.z ⟨i.val-cut k,by have := C.lo; have := C.hi; have := i.isLt; unfold cut at *; omega⟩
def pureIx (j : Fin 2) : A := ⟨j.val,by omega⟩
def ownIx (j : Fin (9-k)) : A := ⟨j.val+2,by have := C.lo; omega⟩
def freeIx (z : Fin (k-5)) : A := ⟨z.val+cut k,by have := C.hi; have := C.lo; unfold cut; omega⟩
theorem lj (j : Fin 2) : label C (pureIx j)=(C.j j).val := by fin_cases j <;> rfl
theorem lu (i : Fin (9-k)) : label C (ownIx C i)=f (C.w i).val := by
  have lo := C.lo
  have hi := C.hi
  have a : ¬(ownIx C i).val<2 := by change ¬i.val+2<2; omega
  have b : (ownIx C i).val<cut k := by change i.val+2<2+(9-k); omega
  simp only [label,dif_neg a,dif_pos b]
  congr 3
theorem lz (z : Fin (k-5)) : label C (freeIx C z)=C.z z := by
  have lo := C.lo
  have hi := C.hi
  have a : ¬(freeIx C z).val<2 := by change ¬z.val+(2+(9-k))<2; omega
  have b : ¬(freeIx C z).val<cut k := by change ¬z.val+cut k<cut k; omega
  simp only [label,dif_neg a,dif_neg b]
  exact congrArg C.z (Fin.ext (by change z.val+cut k-cut k=z.val; omega))

theorem casesSix (i : A) : (∃j,i=pureIx j) ∨ (∃u,i=ownIx C u) ∨ (∃z,i=freeIx C z) := by
  have lo := C.lo
  have hi := C.hi
  by_cases p : i.val<2
  · exact .inl ⟨⟨i.val,p⟩,rfl⟩
  by_cases u : i.val<cut k
  · exact .inr (.inl ⟨⟨i.val-2,by unfold cut at u; omega⟩,Fin.ext (by change i.val=i.val-2+2; omega)⟩)
  · exact .inr (.inr ⟨⟨i.val-cut k,by have := i.isLt; unfold cut at *; omega⟩,Fin.ext (by change i.val=i.val-cut k+cut k; omega)⟩)

theorem index {s} (d : s∈freeFor K f (!c) ∪ (core K.A K.B c \ tagged f c).image f) : ∃i : A,label C i=s := by
  rcases Finset.mem_union.mp d with sf|so
  · by_cases sj : s∈pureSigns K f (!c)
    · let i := C.j.symm ⟨s,sj⟩
      exact ⟨pureIx i,(lj C i).trans (congrArg Subtype.val (C.j.apply_symm_apply _))⟩
    · obtain ⟨z,ze⟩ := C.allZ s sf sj
      exact ⟨freeIx C z,(lz C z).trans ze⟩
  · obtain ⟨w,wm,ws⟩ := Finset.mem_image.mp so
    let u := C.w.symm ⟨w,wm⟩
    have e : (C.w u).val=w := congrArg Subtype.val (C.w.apply_symm_apply _)
    exact ⟨ownIx C u,(lu C u).trans ((congrArg f e).trans ws)⟩

theorem inj (ho : ∀v,Owns K.A K.B v (f v)) : Function.Injective (label C) := by
  intro i j eq
  rcases casesSix C i with ⟨a,rfl⟩|⟨a,rfl⟩|⟨a,rfl⟩ <;> rcases casesSix C j with ⟨b,rfl⟩|⟨b,rfl⟩|⟨b,rfl⟩ <;> simp only [lj,lu,lz] at eq
  · exact congrArg pureIx (C.j.injective (Subtype.ext eq))
  · exact (memUnused.mp (Finset.mem_filter.mp (C.j a).property).1 _ eq.symm).elim
  · exact (C.other b (eq ▸ (C.j a).property)).elim
  · exact (memUnused.mp (Finset.mem_filter.mp (C.j b).property).1 _ eq).elim
  · have col (x) := (coreMem.mp (Finset.mem_sdiff.mp (C.w x).property).1).1
    exact congrArg (ownIx C) (C.w.injective (Subtype.ext (sameOwnerInjective ho ((col _).trans (col _).symm) eq)))
  · exact (memUnused.mp (C.free b) _ eq).elim
  · exact (C.other a (eq.symm ▸ (C.j b).property)).elim
  · exact (memUnused.mp (C.free a) _ eq.symm).elim
  · exact congrArg (freeIx C) (C.injZ eq)

theorem outsideOwner {u p} (um : u∈core K.A K.B c \ tagged f c) (pc : color p=(!c)) : f u≠f p := by
  have uc := (coreMem.mp (Finset.mem_sdiff.mp um).1).1
  intro eq
  have one : f u∈ownerSides f c := Finset.mem_image.mpr ⟨u,mem_sameColor.mpr uc,rfl⟩
  have other : f u∈ownerSides f (!c) := Finset.mem_image.mpr ⟨p,mem_sameColor.mpr pc,eq.symm⟩
  have shared : f u∈paired f := by
    apply Finset.mem_inter.mpr
    cases c
    · exact ⟨other,one⟩
    · exact ⟨one,other⟩
  exact (Finset.mem_sdiff.mp um).2 (Finset.mem_filter.mpr ⟨mem_sameColor.mpr uc,shared⟩)
theorem distinct {p} (pc : color p=(!c)) (i : A) : label C i ≠ f p := by
  rcases casesSix C i with ⟨j,rfl⟩|⟨u,rfl⟩|⟨z,rfl⟩
  · rw [lj]; exact (memUnused.mp (Finset.mem_filter.mp (C.j j).property).1 p).symm
  · rw [lu]; exact outsideOwner (C.w u).property pc
  · rw [lz]; exact (memUnused.mp (C.free z) p).symm
end Cached8101.NineLow
#print axioms Cached8101.NineLow.codes
