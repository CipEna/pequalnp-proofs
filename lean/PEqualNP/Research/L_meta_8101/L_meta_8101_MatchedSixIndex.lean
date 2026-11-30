import PEqualNP.Research.L_meta_8101.L_meta_8101_CoreExteriorNeighbors
import PEqualNP.Research.L_meta_8101.L_meta_8101_MatchedSixRules
namespace Cached8101.M6
open SixCore (core coreMem taggedInCore taggedEquiv)
attribute [local irreducible] core
structure Index (K : Candidate) (f : V → OperandId 20) where
  v : Bool → Fin 6 → V
  allTagged : ∀ c, core K.A K.B c = tagged f c
  tag : ∀ d i, v d i ∈ tagged f d
  onto : ∀ d p, p ∈ core K.A K.B d → ∃ i, v d i = p
  inj : ∀ d, Function.Injective (v d)
  pair : ∀ d i, f (v d i) = f (v (!d) i)
  label : Fin 4 → OperandId 20
  allLabels : ∀ s ∈ unusedSigns f, ∃ r, label r = s
  firstPure : label 0 ∈ pureSigns K f false
  secondPure : label 1 ∈ pureSigns K f true

theorem makeIndex (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (six : (paired f).card = 6)
    (sizes : ∀ d, (core K.A K.B d).card = 6) : Nonempty (Index K f) := by
  classical
  let E := (((tagged f false).orderIsoOfFin ((taggedCount ho false).trans six)).toEquiv).trans (taggedEquiv ho false)
  let a (d) := E.trans (taggedEquiv ho d).symm
  let v (d) (i : Fin 6) : V := (a d i).val
  have taggedV (d i) : v d i ∈ tagged f d := (a d i).property
  have all (d) : core K.A K.B d = tagged f d := (Finset.eq_of_subset_of_card_le (taggedInCore ho pref d)
    (by rw [taggedCount ho d,six,sizes])).symm
  have pair (d i) : f (v d i) = (E i).val := congrArg Subtype.val ((taggedEquiv ho d).apply_symm_apply (E i))
  have pure (d) : (pureSigns K f d).Nonempty := by
    obtain ⟨s,sp,_⟩ := corePureSign K ho (taggedInCore ho pref d (taggedV d 0))
    exact ⟨s,sp⟩
  obtain ⟨j,jp⟩ := pure false
  obtain ⟨k,kp⟩ := pure true
  have jk : j ≠ k := fun e => (Finset.mem_sdiff.mp (pureSubsetFree jp)).2 (e ▸ kp)
  let U := unusedSigns f
  have ju : j ∈ U := (Finset.mem_filter.mp jp).1
  have ku : k ∈ U := (Finset.mem_filter.mp kp).1
  have after : k ∈ U.erase j := Finset.mem_erase.mpr ⟨Ne.symm jk,ku⟩
  have n : U.card + 2 = (paired f).card := sharedUnusedCount ho
  have e1 := Finset.card_erase_add_one ju
  have e2 := Finset.card_erase_add_one after
  obtain ⟨g,h,_,rest⟩ := Finset.card_eq_two.mp (show ((U.erase j).erase k).card = 2 by omega)
  let label : Fin 4 → OperandId 20 := ![j,k,g,h]
  refine ⟨v,all,taggedV,?_,?_,(fun d i => (pair d i).trans (pair (!d) i).symm),label,?_,jp,kp⟩
  · intro d p pd
    let z : ↥(tagged f d) := ⟨p,all d ▸ pd⟩
    exact ⟨(a d).symm z,congrArg Subtype.val ((a d).apply_symm_apply z)⟩
  · intro d p q eq
    exact (a d).injective (Subtype.ext eq)
  · intro s su
    by_cases sj : s = j
    · exact ⟨0,sj.symm⟩
    by_cases sk : s = k
    · exact ⟨1,sk.symm⟩
    have hit : s ∈ ({g,h} : Finset _) := rest ▸ Finset.mem_erase.mpr ⟨sk,Finset.mem_erase.mpr ⟨sj,su⟩⟩
    rcases Finset.mem_insert.mp hit with e|e
    · exact ⟨2,e.symm⟩
    · exact ⟨3,(Finset.mem_singleton.mp e).symm⟩
end Cached8101.M6
#print axioms Cached8101.M6.makeIndex

