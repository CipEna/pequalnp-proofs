import PEqualNP.Research.L_meta_8101.L_meta_8101_P6NineSigns
import PEqualNP.Research.L_meta_8101.L_meta_8101_P6DoubleDiagram
namespace Cached8101.NineDouble
open SixCore (core coreMem taggedInCore)
open Restricted
attribute [local irreducible] core near vertices
set_option maxHeartbeats 1600000
section
attribute [local irreducible] pureSigns unusedSigns freeFor
structure Codes (K : Candidate) (f : V→OperandId 20) (c : Bool) where
  j : Fin 2 ≃ ↥(pureSigns K f (!c))
  z : Fin 3→OperandId 20
  injZ : Function.Injective z
  free : ∀i,z i∈unusedSigns f
  other : ∀i,z i∉pureSigns K f (!c)
  allZ : ∀s∈freeFor K f (!c),s∉pureSigns K f (!c) → ∃i,z i=s

end
theorem codes (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v))
    {c} (k : (paired f).card=8) (a : (core K.A K.B c).card=9) (two : (pureSigns K f (!c)).card=2) :
    Nonempty (Codes K f c) := by
  classical
  let H := pureSigns K f (!c)
  let G := freeFor K f (!c)
  let Q := G \ H
  let F := unusedSigns f \ H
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
  obtain ⟨Z,qz,zf,zc⟩ := Finset.exists_subsuperset_card_eq sub (show Q.card≤3 by omega) (show 3≤F.card by omega)
  let Z3 : Fin 3 ≃ ↥Z := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using zc)).symm
  let J2 : Fin 2 ≃ ↥H := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using two)).symm
  exact ⟨⟨J2,fun i => (Z3 i).val,fun _ _ e => Z3.injective (Subtype.ext e),fun i => (Finset.mem_sdiff.mp (zf (Z3 i).property)).1,
    fun i => (Finset.mem_sdiff.mp (zf (Z3 i).property)).2,fun s sf sp => ⟨Z3.symm ⟨s,qz (Finset.mem_sdiff.mpr ⟨sf,sp⟩)⟩,congrArg Subtype.val (Z3.apply_symm_apply _)⟩⟩⟩

variable {K : Candidate} {f : V→OperandId 20} {c} (C : Codes K f c)
def label (u : V) (i : A) : OperandId 20 :=
  if h : i.val<2 then (C.j ⟨i.val,h⟩).val else if i.val=2 then f u else C.z ⟨i.val-3,by have := i.isLt; omega⟩
def pureIx (j : Fin 2) : A := ⟨j.val,by omega⟩
def freeIx (z : Fin 3) : A := ⟨z.val+3,by omega⟩
theorem lj (u) (j : Fin 2) : label C u (pureIx j)=(C.j j).val := by fin_cases j <;> rfl
theorem lu (u) : label C u 2=f u := rfl
theorem lz (u) (z : Fin 3) : label C u (freeIx z)=C.z z := by fin_cases z <;> rfl
theorem index (u) {s} (d : s∈freeFor K f (!c) ∪ ({u} : Finset V).image f) : ∃i : A,label C u i=s := by
  rcases Finset.mem_union.mp d with sf|so
  · by_cases sj : s∈pureSigns K f (!c)
    · let i := C.j.symm ⟨s,sj⟩
      exact ⟨pureIx i,(lj C u i).trans (congrArg Subtype.val (C.j.apply_symm_apply _))⟩
    · obtain ⟨z,ze⟩ := C.allZ s sf sj
      exact ⟨freeIx z,(lz C u z).trans ze⟩
  · have eq : s=f u := by simpa only [Finset.image_singleton,Finset.mem_singleton] using so
    exact ⟨2,(lu C u).trans eq.symm⟩

theorem casesSix (i : A) : (∃j,i=pureIx j) ∨ i=2 ∨ ∃z,i=freeIx z := by
  fin_cases i
  · exact .inl ⟨0,rfl⟩
  · exact .inl ⟨1,rfl⟩
  · exact .inr (.inl rfl)
  · exact .inr (.inr ⟨0,rfl⟩)
  · exact .inr (.inr ⟨1,rfl⟩)
  · exact .inr (.inr ⟨2,rfl⟩)
theorem inj (u : V) : Function.Injective (label C u) := by
  intro i j eq
  rcases casesSix i with ⟨a,rfl⟩|rfl|⟨a,rfl⟩ <;> rcases casesSix j with ⟨b,rfl⟩|rfl|⟨b,rfl⟩ <;> simp only [lj,lu,lz] at eq
  · exact congrArg pureIx (C.j.injective (Subtype.ext eq))
  · exact (memUnused.mp (Finset.mem_filter.mp (C.j a).property).1 u eq.symm).elim
  · exact (C.other b (eq ▸ (C.j a).property)).elim
  · exact (memUnused.mp (Finset.mem_filter.mp (C.j b).property).1 u eq).elim
  · rfl
  · exact (memUnused.mp (C.free b) u eq).elim
  · exact (C.other a (eq.symm ▸ (C.j b).property)).elim
  · exact (memUnused.mp (C.free a) u eq.symm).elim
  · exact congrArg freeIx (C.injZ eq)

theorem distinct {u p} (um : u∈core K.A K.B c \ tagged f c) (pt : p∈tagged f (!c)) (i : A) : label C u i ≠ f p := by
  dsimp only [label]
  split
  · exact (memUnused.mp (Finset.mem_filter.mp (C.j _).property).1 p).symm
  · split
    · exact NineAxes.otherOwner um pt
    · exact (memUnused.mp (C.free _) p).symm
end Cached8101.NineDouble
#print axioms Cached8101.NineDouble.codes
