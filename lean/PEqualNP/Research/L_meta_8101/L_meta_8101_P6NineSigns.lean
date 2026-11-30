import PEqualNP.Research.L_meta_8101.L_meta_8101_P6NineAxes
namespace Cached8101.NineAxes
open SixCore (core coreMem taggedInCore)
open Restricted
attribute [local irreducible] core vertices near
set_option maxHeartbeats 1100000
theorem otherOwner {K : Candidate} {f : V→OperandId 20} {c u p}
    (um : u∈core K.A K.B c \ tagged f c) (pt : p∈tagged f (!c)) : f u≠f p := by
  obtain ⟨ud,ut⟩ := Finset.mem_sdiff.mp um
  intro eq
  exact ut (Finset.mem_filter.mpr ⟨mem_sameColor.mpr (coreMem.mp ud).1,eq ▸ (Finset.mem_filter.mp pt).2⟩)
theorem frameOfPure (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v)) {c}
    (one : (pureSigns K f (!c)).card=1) : Nonempty (SmallFrame K f c) := by
  obtain ⟨j,js⟩ := Finset.card_eq_one.mp one
  have jm : j∈pureSigns K f (!c) := js ▸ Finset.mem_singleton_self _
  have broad : core K.A K.B (!c) ⊆ sector K (!c) j := by simpa only [js,Finset.singleton_biUnion] using pureCovers K ho (!c)
  exact ⟨⟨j,js,broad.trans Finset.inter_subset_left,pureSubsetFree jm⟩⟩

/-- The omissions of a free secondary have at most one point on each matched pencil,
even if that secondary has a singleton opposite sector. -/
theorem crossOmissions (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) {c} (fr : SmallFrame K f c)
    {s m} (sq : s∈secondary K f c fr.j) (mt : m∈tagged f c) :
    (omissions K (!c) s ∩ near m).card≤1 := by
  classical
  have su := (Finset.mem_sdiff.mp (Finset.mem_erase.mp sq).2).1
  have notPure : s∉pureSigns K f (!c) := fun sm => (Finset.mem_erase.mp sq).1 (Finset.mem_singleton.mp (fr.unique ▸ sm))
  have mc := mem_sameColor.mp (Finset.mem_filter.mp mt).1
  by_cases yes : (omissions K (!c) s).Nonempty
  · obtain ⟨y,ym,_⟩ := oneOmitPencil K su notPure yes
    simp only [Bool.not_not] at ym
    have existsOther : ∃ v∈sector K c s,v≠m := by
      by_contra! only
      have eq := only _ ym
      have ow : Owns K.A K.B m s := ⟨eq ▸ (Finset.mem_inter.mp ym).1,fun v vm vc =>
        only v (Finset.mem_inter.mpr ⟨vm,mem_sameColor.mpr (vc.trans mc)⟩)⟩
      exact tightTagCannotOwnUnused K ho pref tight mt su ow
    obtain ⟨v,vs,vm⟩ := existsOther
    have vc := mem_sameColor.mp (Finset.mem_inter.mp vs).2
    have cover : omissions K (!c) s⊆near v := omissionPencil (by simpa only [Bool.not_not] using vc) (Finset.mem_inter.mp vs).1
    exact (Finset.card_le_card (Finset.inter_subset_inter cover Finset.Subset.rfl)).trans (commonSmall _ _ vm)
  · simp only [Finset.not_nonempty_iff_eq_empty.mp yes,Finset.empty_inter,Finset.card_empty,Nat.zero_le]

structure Singles (K : Candidate) (f : V→OperandId 20) (c : Bool) (fr : SmallFrame K f c) where
  z : Fin 4→OperandId 20
  injZ : Function.Injective z
  unused : ∀i,z i∈unusedSigns f
  distinct : ∀i,z i≠fr.j
  allZ : ∀s∈secondary K f c fr.j,∃i,z i=s
  wide : ∀i,i≠0 → z i∈secondary K f c fr.j → (omissions K (!c) (z i)).card≤1

theorem singles (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (k : (paired f).card=8) (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=8)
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
  obtain ⟨Z,qz,zf,zc⟩ := Finset.exists_subsuperset_card_eq sub (show Q.card≤4 by change Q.card+_+3=_ at num; omega)
    (show 4≤F.card by change F.card+1=_ at fc; omega)
  let H := Q.filter fun s => (sector K c s).card≤1
  have pool := poolSizeBound K ho pref c
  have max := oneThinInFive K ho pref (c:=c) (by omega) (by omega)
  have inc : H ⊆ (activePool K f c).filter fun s => (sector K c s).card≤1 := by
    intro t tm
    obtain ⟨tq,tw⟩ := Finset.mem_filter.mp tm
    have np : t∉pureSigns K f (!c) := fun tm => (Finset.mem_erase.mp tq).1 (Finset.mem_singleton.mp (fr.unique ▸ tm))
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_erase.mp tq).2).1,np⟩),tw⟩
  have single := (Finset.card_le_card inc).trans max
  let E : Fin 4 ≃ ↥Z := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using zc)).symm
  have arrange : ∃R : Fin 4 ≃ ↥Z, ∀i,(R i).val∈H → i=0 := by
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
end Cached8101.NineAxes
#print axioms Cached8101.NineAxes.crossOmissions
#print axioms Cached8101.NineAxes.singles
