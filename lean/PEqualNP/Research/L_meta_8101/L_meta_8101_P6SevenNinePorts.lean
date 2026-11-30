import PEqualNP.Research.L_meta_8101.L_meta_8101_P6NineSigns
import PEqualNP.Research.L_meta_8101.L_meta_8101_P6SevenDiagram
namespace Cached8101.SevenNine
open SixCore (core coreMem taggedInCore)
open Restricted
open SevenTenProjection (P A M mate line Diagram)
attribute [local irreducible] core vertices near tagged
set_option maxHeartbeats 1500000
structure Singles (K : Candidate) (f : V→OperandId 20) (c : Bool) (fr : SmallFrame K f c) where
  z : Fin 3→OperandId 20
  injZ : Function.Injective z
  unused : ∀i,z i∈unusedSigns f
  distinct : ∀i,z i≠fr.j
  allZ : ∀s∈secondary K f c fr.j,∃i,z i=s
  wide : ∀i,i≠0 → z i∈secondary K f c fr.j → (omissions K (!c) (z i)).card≤1

theorem singles (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (k : (paired f).card=7) (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=8)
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
  obtain ⟨Z,qz,zf,zc⟩ := Finset.exists_subsuperset_card_eq sub (show Q.card≤3 by change Q.card+_+3=_ at num; omega)
    (show 3≤F.card by change F.card+1=_ at fc; omega)
  let H := Q.filter fun s => (sector K c s).card≤1
  have pool := poolSizeBound K ho pref c
  have max := oneThinInFive K ho pref (c:=c) (by omega) (by omega)
  have inc : H ⊆ (activePool K f c).filter fun s => (sector K c s).card≤1 := by
    intro t tm
    obtain ⟨tq,tw⟩ := Finset.mem_filter.mp tm
    have np : t∉pureSigns K f (!c) := fun tm => (Finset.mem_erase.mp tq).1 (Finset.mem_singleton.mp (fr.unique ▸ tm))
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_erase.mp tq).2).1,np⟩),tw⟩
  have single := (Finset.card_le_card inc).trans max
  let E : Fin 3 ≃ ↥Z := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using zc)).symm
  have arrange : ∃R : Fin 3 ≃ ↥Z, ∀i,(R i).val∈H → i=0 := by
    by_cases ex : H.Nonempty
    · obtain ⟨x,xm⟩ := ex
      let ix := E.symm ⟨x,qz (Finset.mem_filter.mp xm).1⟩
      let R := (Equiv.swap 0 ix).trans E
      have eq : (R 0).val=x := by change (E (Equiv.swap 0 ix 0)).val=x; rw [Equiv.swap_apply_left]; exact congrArg Subtype.val (E.apply_symm_apply _)
      exact ⟨R,fun i im => R.injective (Subtype.ext ((Finset.card_le_one.mp single _ im _ xm).trans eq.symm))⟩
    · exact ⟨E,fun i im => (ex ⟨_,im⟩).elim⟩
  obtain ⟨R,arr⟩ := arrange
  refine ⟨⟨fun i => (R i).val,fun _ _ e => R.injective (Subtype.ext e),fun i => (Finset.mem_erase.mp (zf (R i).property)).2,
    fun i => (Finset.mem_erase.mp (zf (R i).property)).1,fun t tm => ⟨R.symm ⟨t,qz tm⟩,congrArg Subtype.val (R.apply_symm_apply _)⟩,?_⟩⟩
  intro i ne iq
  have two : 2≤(sector K c (R i).val).card := by
    by_contra! h
    exact ne (arr i (Finset.mem_filter.mpr ⟨iq,by omega⟩))
  exact doubleOmitCap K (by simpa only [Bool.not_not] using two)

private theorem namedFirst {α : Type} [DecidableEq α] {k : Nat} [NeZero k]
    (D : Finset α) (sz : D.card=k) {x} (mem : x∈D) : ∃ e : Fin k≃↥D, (e 0).val=x := by
  classical
  let E : Fin k ≃ ↥D := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using sz)).symm
  let i := E.symm ⟨x,mem⟩
  refine ⟨(Equiv.swap 0 i).trans E,?_⟩
  change (E (Equiv.swap 0 i 0)).val=x
  rw [Equiv.swap_apply_left]
  exact congrArg Subtype.val (E.apply_symm_apply _)

structure Ports (K : Candidate) (f : V→OperandId 20) (c : Bool) (fr : SmallFrame K f c) (n : Nat) where
  w : Fin 2 ≃ ↥(core K.A K.B c \ tagged f c)
  z : Fin 3 → OperandId 20
  unused : ∀i,z i∈unusedSigns f
  spareNe : ∀i,z i≠fr.j
  injZ : Function.Injective z
  allZ : ∀s∈secondary K f c fr.j,∃i,z i=s
  cross : z 0∈secondary K f c fr.j → ∀u∈core K.A K.B c \ tagged f c,(omissions K (!c) (z 0) ∩ near u).card≤1
  special : ∀i,z i∈secondary K f c fr.j → 0 < i.val → 2+i.val<n → omissions K (!c) (z i)⊆near (w 0).val
  wide : ∀i,z i∈secondary K f c fr.j → n≤2+i.val → (omissions K (!c) (z i)).card≤1

theorem ports (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (k : (paired f).card=7) (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=8)
    (fr : SmallFrame K f c) : Nonempty (Ports K f c fr 3) ∨ Nonempty (Ports K f c fr 4) := by
  classical
  obtain ⟨Z⟩ := singles K ho pref k a b fr
  let U := core K.A K.B c \ tagged f c
  let Q := secondary K f c fr.j
  have count : U.card=2 := by change (core K.A K.B c \ tagged f c).card=_; rw [Finset.card_sdiff_of_subset (taggedInCore ho pref c),a,taggedCount ho,k]
  by_cases ex : ∃u∈U, Z.z 0∈Q ∧ 1<(omissions K (!c) (Z.z 0) ∩ near u).card
  · obtain ⟨u,um,sq,mass⟩ := ex
    obtain ⟨W,w0⟩ := namedFirst U count um
    have hit : (omissions K (!c) (Z.z 0)).Nonempty := Finset.card_pos.mp (by have := Finset.card_le_card (Finset.inter_subset_left : omissions K (!c) (Z.z 0) ∩ near u ⊆ _); omega)
    have np : Z.z 0∉pureSigns K f (!c) := fun h => Z.distinct 0 (Finset.mem_singleton.mp (fr.unique ▸ h))
    obtain ⟨y,_,sub⟩ := oneOmitPencil K (Z.unused 0) np hit
    have yu : y=u := by
      by_contra ne
      have lim := (Finset.card_le_card (Finset.inter_subset_inter sub (Finset.Subset.rfl (s:=near u)))).trans (commonSmall _ _ ne)
      omega
    let sw : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
    have inv (i : Fin 3) : sw (sw i)=i := Equiv.swap_apply_self _ _ _
    refine .inr ⟨⟨W,fun i => Z.z (sw i),fun i => Z.unused _,fun i => Z.distinct _,Z.injZ.comp sw.injective,?_,?_,?_,?_⟩⟩
    · intro s sm; obtain ⟨i,eq⟩ := Z.allZ _ sm; exact ⟨sw i,by rw [inv,eq]⟩
    · intro s _ _
      exact (Finset.card_le_card Finset.inter_subset_left).trans (Z.wide (sw 0) (by decide) s)
    · intro i _ pos low
      have i1 : i=1 := Fin.ext (by change i.val=1; omega)
      subst i
      have e : sw 1=0 := by decide
      simpa only [e,w0,yu] using sub
    · intro i sm hi
      apply Z.wide _ _ sm
      have i2 : i=2 := Fin.ext (by change i.val=2; have := i.isLt; omega)
      subst i
      decide
  · refine .inl ⟨⟨(U.orderIsoOfFin count).toEquiv,Z.z,Z.unused,Z.distinct,Z.injZ,Z.allZ,?_,?_,?_⟩⟩
    · intro sq u um
      exact Nat.le_of_not_gt (fun large => ex ⟨u,um,sq,large⟩)
    · intro i _ pos low; omega
    · intro i sm high
      exact Z.wide _ (fun eq => by subst i; exact (by decide : ¬3≤2+(0:Fin 3).val) high) sm
end Cached8101.SevenNine
#print axioms Cached8101.SevenNine.ports
