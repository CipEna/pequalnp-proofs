import PEqualNP.Research.L_meta_8101.L_meta_8101_P6NineSigns
import PEqualNP.Research.L_meta_8101.L_meta_8101_P6RecipDiagram
namespace Cached8101.TrimSix
open RecipSix (P M A mate line Diagram)
open SixCore (core coreMem taggedInCore)
open Restricted

attribute [local irreducible] core vertices near tagged
set_option maxHeartbeats 1500000
structure Singles (K : Candidate) (f : V→OperandId 20) (c : Bool) (fr : SmallFrame K f c) where
  z : Fin 2→OperandId 20
  injZ : Function.Injective z
  unused : ∀i,z i∈unusedSigns f
  distinct : ∀i,z i≠fr.j
  allZ : ∀s∈secondary K f c fr.j,∃i,z i=s
  firstActive : (secondary K f c fr.j).Nonempty → z 0∈secondary K f c fr.j
  onlyThin : ∀i,z i∈secondary K f c fr.j → (sector K c (z i)).card≤1 → i=0
  wide : ∀i,i≠0 → z i∈secondary K f c fr.j → (omissions K (!c) (z i)).card≤1

theorem singles (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (k : (paired f).card=6) (a : 9 ≤ (core K.A K.B c).card) (b : (core K.A K.B (!c)).card=8)
    (fr : SmallFrame K f c) : Nonempty (Singles K f c fr) := by
  classical
  let Q := secondary K f c fr.j
  let F := (unusedSigns f).erase fr.j
  have sub : Q⊆F := fun s sm => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp sm).1,(Finset.mem_sdiff.mp (Finset.mem_erase.mp sm).2).1⟩
  have num := secondaryCount K ho fr
  have one : (pureSigns K f (!c)).card=1 := by rw [fr.unique,Finset.card_singleton]
  obtain ⟨v,vd⟩ := Finset.card_pos.mp (show 0<(core K.A K.B c).card by omega)
  obtain ⟨s,sm,_,_⟩ := corePureSign K ho vd
  have pos := Finset.card_pos.mpr (show (pureSigns K f c).Nonempty from ⟨s,sm⟩)
  have holes : (unusedSigns f).card+2=(paired f).card := sharedUnusedCount ho
  have fc := Finset.card_erase_add_one (Finset.mem_sdiff.mp fr.dest).1
  obtain ⟨Z,qz,zf,zc⟩ := Finset.exists_subsuperset_card_eq sub (show Q.card≤2 by change Q.card+_+3=_ at num; omega)
    (show 2≤F.card by change F.card+1=_ at fc; omega)
  let H := Q.filter fun s => (sector K c s).card≤1
  have pool := poolSizeBound K ho pref c
  have max := oneThinInFive K ho pref (c:=c) (by omega) (by omega)
  have inc : H ⊆ (activePool K f c).filter fun s => (sector K c s).card≤1 := by
    intro t tm
    obtain ⟨tq,tw⟩ := Finset.mem_filter.mp tm
    have np : t∉pureSigns K f (!c) := fun tm => (Finset.mem_erase.mp tq).1 (Finset.mem_singleton.mp (fr.unique ▸ tm))
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_erase.mp tq).2).1,np⟩),tw⟩
  have single := (Finset.card_le_card inc).trans max
  let E : Fin 2 ≃ ↥Z := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using zc)).symm
  have arrange : ∃R : Fin 2 ≃ ↥Z, (Q.Nonempty → (R 0).val∈Q) ∧ ∀i,(R i).val∈H → i=0 := by
    by_cases ex : H.Nonempty
    · obtain ⟨x,xm⟩ := ex
      let ix := E.symm ⟨x,qz (Finset.mem_filter.mp xm).1⟩
      let R := (Equiv.swap 0 ix).trans E
      have eq : (R 0).val=x := by change (E (Equiv.swap 0 ix 0)).val=x; rw [Equiv.swap_apply_left]; exact congrArg Subtype.val (E.apply_symm_apply _)
      exact ⟨R,fun _ => eq ▸ (Finset.mem_filter.mp xm).1,fun i im => R.injective (Subtype.ext ((Finset.card_le_one.mp single _ im _ xm).trans eq.symm))⟩
    · by_cases existsQ : Q.Nonempty
      · obtain ⟨x,xm⟩ := existsQ
        let ix := E.symm ⟨x,qz xm⟩
        let R := (Equiv.swap 0 ix).trans E
        have eq : (R 0).val=x := by change (E (Equiv.swap 0 ix 0)).val=x; rw [Equiv.swap_apply_left]; exact congrArg Subtype.val (E.apply_symm_apply _)
        exact ⟨R,fun _ => eq ▸ xm,fun i im => (ex ⟨_,im⟩).elim⟩
      · exact ⟨E,fun h => (existsQ h).elim,fun i im => (ex ⟨_,im⟩).elim⟩
  obtain ⟨R,first,arr⟩ := arrange
  refine ⟨⟨fun i => (R i).val,fun _ _ e => R.injective (Subtype.ext e),fun i => (Finset.mem_erase.mp (zf (R i).property)).2,
    fun i => (Finset.mem_erase.mp (zf (R i).property)).1,fun t tm => ⟨R.symm ⟨t,qz tm⟩,congrArg Subtype.val (R.apply_symm_apply _)⟩,first,fun i iq iw => arr i (Finset.mem_filter.mpr ⟨iq,iw⟩),?_⟩⟩
  intro i ne iq
  have two : 2≤(sector K c (R i).val).card := by
    by_contra! h
    exact ne (arr i (Finset.mem_filter.mpr ⟨iq,by omega⟩))
  exact doubleOmitCap K (by simpa only [Bool.not_not] using two)

structure Codes (K : Candidate) (f : V→OperandId 20) (c : Bool) where
  fr : SmallFrame K f c
  s : Singles K f c fr
  chosen : Finset V
  subset : chosen ⊆ core K.A K.B c \ tagged f c
  covers : ∀p∈core K.A K.B (!c),∀u∈core K.A K.B c \ tagged f c,p∈vertices K.A K.B (f u) → u∈chosen
  w : Fin 3 ≃ ↥chosen
variable {K : Candidate} {f : V→OperandId 20} {c} (C : Codes K f c)
def own (i : Fin 3) : A := ⟨i.val,by omega⟩
def aux (i : Fin 2) : A := ⟨3+i.val,by omega⟩
def label (i : A) := if h : i.val<3 then f (C.w ⟨i.val,h⟩).val else C.s.z ⟨i.val-3,by have := i.isLt; omega⟩
theorem lu (i : Fin 3) : label C (own i)=f (C.w i).val := by fin_cases i <;> rfl
theorem lz (i : Fin 2) : label C (aux i)=C.s.z i := by fin_cases i <;> rfl
def eligible (i : A) := i.val<3 ∨ label C i ∈ secondary K f c C.fr.j
noncomputable def used (i : A) : Finset V := by classical exact if eligible C i then vertices K.A K.B (label C i) else ∅
noncomputable def omitted (i : A) : Finset V :=
  if label C i∈secondary K f c C.fr.j then omissions K (!c) (label C i) else ∅
theorem usedHit {i p} (h : p∈used C i) : p∈vertices K.A K.B (label C i) := by
  unfold used at h; split at h
  · exact h
  · simp at h
theorem useOf {i p} (en : eligible C i) (h : p∈vertices K.A K.B (label C i)) : p∈used C i := by
  classical
  simpa only [used,if_pos en] using h
theorem linj (ho : ∀v,Owns K.A K.B v (f v)) : Function.Injective (label C) := by
  intro i j eq
  dsimp only [label] at eq
  split at eq <;> split at eq
  · have pc (s) := (coreMem.mp (Finset.mem_sdiff.mp (C.subset (C.w s).property)).1).1
    have e := sameOwnerInjective ho ((pc _).trans (pc _).symm) eq
    exact Fin.ext (congrArg (fun x : Fin 3 => x.val) (C.w.injective (Subtype.ext e)))
  · exact (memUnused.mp (C.s.unused _) _ eq).elim
  · exact (memUnused.mp (C.s.unused _) _ eq.symm).elim
  · have e := congrArg Fin.val (C.s.injZ eq)
    exact Fin.ext (by simp only at e; omega)
end Cached8101.TrimSix
#print axioms Cached8101.TrimSix.singles
