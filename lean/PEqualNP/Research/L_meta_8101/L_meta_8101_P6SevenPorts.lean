import PEqualNP.Research.L_meta_8101.L_meta_8101_TenEightDeletionFrame
import PEqualNP.Research.L_meta_8101.L_meta_8101_MatchedSizeWindow
import PEqualNP.Research.L_meta_8101.L_meta_8101_P6SevenDiagram
namespace Cached8101.SevenTenProjection
open SixCore (core coreMem taggedInCore)
open Restricted
attribute [local irreducible] core vertices near tagged
set_option maxHeartbeats 1800000
structure Ports (K : Candidate) (f : V→OperandId 20) (c : Bool) (T : TenPool K f c) (n : Nat) where
  w : Fin 3 ≃ ↥(core K.A K.B c \ tagged f c)
  z : Fin 2 → OperandId 20
  unused : ∀i, z i∈unusedSigns f
  spareNe : ∀i,z i≠T.frame.j
  injZ : Function.Injective z
  allZ : ∀s∈secondary K f c T.frame.j,∃i,z i=s
  special : ∀i, z i∈secondary K f c T.frame.j → 3+i.val<n → omissions K (!c) (z i)⊆near (w 0).val
  wide : ∀i, z i∈secondary K f c T.frame.j → n ≤ 3+i.val → (omissions K (!c) (z i)).card≤1

private theorem namedFirst {α : Type} [DecidableEq α] {k : Nat} [NeZero k]
    (D : Finset α) (sz : D.card=k) {x} (mem : x∈D) : ∃ e : Fin k≃↥D, (e 0).val=x := by
  classical
  let E : Fin k ≃ ↥D := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using sz)).symm
  let i := E.symm ⟨x,mem⟩
  refine ⟨(Equiv.swap 0 i).trans E,?_⟩
  change (E (Equiv.swap 0 i 0)).val=x
  rw [Equiv.swap_apply_left]
  exact congrArg Subtype.val (E.apply_symm_apply _)

theorem ports (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (eight : (paired f).card=7)
    {c} (a : (core K.A K.B c).card=10) (T : TenPool K f c) :
    Nonempty (Ports K f c T 3) ∨ Nonempty (Ports K f c T 4) := by
  classical
  let Q := secondary K f c T.frame.j
  let F := (unusedSigns f).erase T.frame.j
  let U := core K.A K.B c \ tagged f c
  have two : U.card=3 := by
    rw [show U=core K.A K.B c \ tagged f c from rfl,Finset.card_sdiff_of_subset (taggedInCore ho pref c),a,taggedCount ho,eight]
  have sub : Q⊆F := by
    intro s sm
    obtain ⟨sj,sf⟩ := Finset.mem_erase.mp sm
    exact Finset.mem_erase.mpr ⟨sj,(Finset.mem_sdiff.mp sf).1⟩
  have qsz := secondaryCount K ho T.frame
  have pure := purityFloorBound K ho pref tight c
  rw [eight,a] at pure
  change 2≤(pureSigns K f c).card at pure
  have holes : (unusedSigns f).card+2=(paired f).card := sharedUnusedCount ho
  have fc := Finset.card_erase_add_one (Finset.mem_sdiff.mp T.frame.dest).1
  obtain ⟨Z,qz,zf,zc⟩ := Finset.exists_subsuperset_card_eq sub (show Q.card≤2 by change Q.card+_+3=_ at qsz; omega)
    (show 2≤F.card by change F.card+1=_ at fc; omega)
  have pack {n} (W : Fin 3 ≃ ↥U) (E : Fin 2 ≃ ↥Z)
      (sp : ∀i,(E i).val∈Q → 3+i.val<n → omissions K (!c) (E i).val⊆near (W 0).val)
      (wd : ∀i,(E i).val∈Q → n ≤ 3+i.val → (omissions K (!c) (E i).val).card≤1) :
      Nonempty (Ports K f c T n) :=
    ⟨⟨W,fun i => (E i).val,fun i => (Finset.mem_erase.mp (zf (E i).property)).2,
      fun i => (Finset.mem_erase.mp (zf (E i).property)).1,fun _ _ eq => E.injective (Subtype.ext eq),
      fun s sm => ⟨E.symm ⟨s,qz sm⟩,congrArg Subtype.val (E.apply_symm_apply _)⟩,sp,wd⟩⟩
  let H := thinSecondaries K f c T.frame.j
  have cap {s} (sq : s∈Q) (out : s∉H) : (omissions K (!c) s).card≤1 := by
    have wide : 2≤(sector K c s).card := by
      by_contra! h
      exact out (Finset.mem_filter.mpr ⟨sq,by omega⟩)
    exact doubleOmitCap K (by simpa only [Bool.not_not] using wide)
  by_cases ex : H.Nonempty
  · obtain ⟨s,sm⟩ := ex
    obtain ⟨sq,sw⟩ := Finset.mem_filter.mp sm
    obtain ⟨u,um,_,anch⟩ := secondaryThinAnchor K ho pref tight a T sq sw
    obtain ⟨W,w0⟩ := namedFirst U two um
    obtain ⟨E,e0⟩ := namedFirst Z zc (qz sq)
    have atMost : H.card≤1 := oneThinSecondary K ho pref a T
    apply Or.inr (pack W E ?_ ?_)
    · intro i _ lt
      have iz : i=0 := Fin.ext (by change _=0; omega)
      simpa only [iz,e0,w0] using anch
    · intro i iq high
      apply cap iq
      intro ih
      have eq := Finset.card_le_one.mp atMost _ ih _ sm
      have iz : i=0 := E.injective (Subtype.ext (eq.trans e0.symm))
      subst i
      exact (by decide : ¬4 ≤ 3+(0 : Fin 2).val) high
  · apply Or.inl (pack (U.orderIsoOfFin two).toEquiv (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using zc)).symm ?_ ?_)
    · intro i _ lt; omega
    · intro i iq _; exact cap iq (fun h => ex ⟨_,h⟩)
end Cached8101.SevenTenProjection
#print axioms Cached8101.SevenTenProjection.ports
