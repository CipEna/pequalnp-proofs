import PEqualNP.Research.L_meta_8101.L_meta_8101_SixTwelveSeven
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices

theorem sixWidePurity (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (six : (paired f).card = 6)
    {c} (big : 10 ≤ (core K.A K.B c).card) (small : (core K.A K.B (!c)).card = 7) :
    (pureSigns K f (!c)).card = 1 ∧ 2 ≤ (pureSigns K f c).card ∧
      (11 ≤ (core K.A K.B c).card → 3 ≤ (pureSigns K f c).card) := by
  classical
  let Q := pureSigns K f c
  let P := pureSigns K f (!c)
  let F := freeFor K f c
  let W := unpairedCoreSigns K f c
  let R := F ∪ W
  let D := core K.A K.B c
  let n (s) := (Split.clients K f c s).card
  have one {d} (pos : 0 < (core K.A K.B d).card) : 0 < (pureSigns K f d).card := by
    obtain ⟨p,pd⟩ := Finset.card_pos.mp pos
    obtain ⟨j,jp,_,_⟩ := corePureSign K ho pd
    exact Finset.card_pos.mpr ⟨j,jp⟩
  have pp : 0 < P.card := one (by omega)
  have qp : 0 < Q.card := one (by omega)
  have holes : (unusedSigns f).card+2 = (paired f).card := sharedUnusedCount ho
  have part : F.card+P.card = (unusedSigns f).card := freePartition K f c
  have w1 : W.card ≤ 1 := by
    have rem := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
    have tc := (taggedCount ho (!c)).trans six
    exact Finset.card_image_le.trans (by omega)
  have inc : pencilDestinations K f c ⊆ R := Finset.filter_subset _ _
  have load : D.card ≤ ∑ s ∈ R, n s := (liftedDemand K ho pref c inc).1
  have cap (s) (_ : s ∈ R) : n s ≤ 3 := Split.clientsCapacity K ho c s
  have lim := incidenceCap R n 3 cap
  have union : R.card ≤ F.card+W.card := Finset.card_union_le F W
  change 10 ≤ D.card at big
  have ps : P.card=1 := by omega
  refine ⟨ps,?_,?_⟩
  · change 2 ≤ Q.card
    by_contra! weak
    obtain ⟨j,single⟩ := Finset.card_eq_one.mp (show Q.card = 1 by omega)
    have jp : j ∈ Q := single ▸ Finset.mem_singleton_self _
    have broad : D ⊆ sector K c j := by
      simpa only [show pureSigns K f c = {j} from single,Finset.singleton_biUnion] using pureCovers K ho c
    have dead : (Split.clients K f c j).card ≤ 0 := by
      by_contra! active
      have le : D.card ≤ 6 := (Finset.card_le_card broad).trans (activeSix K f c j active)
      omega
    have lose := Split.weakLabelPenalty K ho pref c (pureSubsetFree jp) dead
    change D.card + 3*P.card + 9 ≤ _ at lose
    omega
  · intro eleven
    change 11 ≤ D.card at eleven
    have wide (s) (sf : s ∈ R) : 2 ≤ n s := by
      have fl := individualFloor cap (n := n) (by omega : 11 ≤ ∑ s ∈ R, n s) sf
      omega
    have cover := Finset.card_le_card (pureCovers K ho c)
    change D.card ≤ (Q.biUnion (sector K c)).card at cover
    have pc : (Q.biUnion (sector K c)).card ≤ Q.card*5 := Finset.card_biUnion_le_card_mul Q _ 5
      (fun s sq => sectorFiveOfTwo K f c s (wide s (Finset.mem_union_left _ (pureSubsetFree sq))))
    change 3 ≤ Q.card
    omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.sixWidePurity

