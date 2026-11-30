import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenWideGlobal
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near tagged

theorem sevenTenPurity (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (seven : (paired f).card=7)
    {c} (big : (core K.A K.B c).card=10) (small : (core K.A K.B (!c)).card=7) :
    (pureSigns K f (!c)).card = 1 ∧ 2 ≤ (pureSigns K f c).card ∧
    (∀ s ∈ pureSigns K f (!c), core K.A K.B (!c) ⊆ sector K (!c) s ∧ Split.clients K f (!c) s = ∅) := by
  classical
  let R := activePool K f c
  let n (s) := (Split.clients K f c s).card
  have ip : pencilDestinations K f c ⊆ R := Finset.filter_subset _ _
  have tc := (taggedCount ho (!c)).trans seven
  have eqSmall := (Finset.eq_of_subset_of_card_le (taggedInCore ho pref (!c)) (by omega)).symm
  have eqR : R = freeFor K f c := by simp only [R,activePool,unpairedCoreSigns,eqSmall,Finset.sdiff_self,Finset.image_empty,Finset.union_empty]
  have pos {d} (n : 0 < (core K.A K.B d).card) : 0 < (pureSigns K f d).card := by
    obtain ⟨p,pd⟩ := Finset.card_pos.mp n
    obtain ⟨s,sp,_,_⟩ := corePureSign K ho pd
    exact Finset.card_pos.mpr ⟨s,sp⟩
  have sp := pos (d := !c) (by omega)
  have bp := pos (d := c) (by omega)
  have uf : (unusedSigns f).card+2=(paired f).card := sharedUnusedCount ho
  have part := freePartition K f c
  rw [←eqR] at part
  have cap (s) (_ : s ∈ R) : n s ≤ 3 := Split.clientsCapacity K ho c s
  have load : (core K.A K.B c).card ≤ ∑ s ∈ R, n s := (liftedDemand K ho pref c ip).1
  have sum := incidenceCap R n 3 cap
  have one : (pureSigns K f (!c)).card = 1 := by omega
  refine ⟨one,?_,?_⟩
  · by_contra! notTwo
    obtain ⟨s,eq⟩ := Finset.card_eq_one.mp (show (pureSigns K f c).card=1 by omega)
    have broad : core K.A K.B c ⊆ sector K c s := by simpa only [eq,Finset.singleton_biUnion] using pureCovers K ho c
    have sr : s ∈ R := eqR ▸ pureSubsetFree (show s ∈ pureSigns K f c from eq ▸ Finset.mem_singleton_self _)
    have fl := individualFloor cap load sr
    have act : 0 < n s := by omega
    have lim := (Finset.card_le_card broad).trans (activeSix K f c s act)
    omega
  · intro s sq
    obtain ⟨t,eq⟩ := Finset.card_eq_one.mp one
    have st := Finset.mem_singleton.mp (eq ▸ sq)
    subst t
    have broad : core K.A K.B (!c) ⊆ sector K (!c) s := by simpa only [eq,Finset.singleton_biUnion] using pureCovers K ho (!c)
    refine ⟨broad,Finset.card_eq_zero.mp ?_⟩
    by_contra! pos
    have lim := (Finset.card_le_card broad).trans (activeSix K f (!c) s (by omega))
    omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.sevenTenPurity

