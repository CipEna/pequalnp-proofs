import PEqualNP.Research.L_meta_8101.L_meta_8101_SmallSupplyRouting
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)

theorem sevenTenFalse (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (c : Bool)
    (ten : (core K.A K.B c).card = 10) (seven : (core K.A K.B (!c)).card = 7) : False := by
  classical
  let F := freeFor K f c
  let U := unpairedCoreSigns K f c
  let R := F ∪ U
  let L := Split.clients K f c
  let n (s) := (L s).card
  let I := Split.incidences K f c
  have fc : F.card ≤ 2 := fiveFreeWidth K ho pref five c
  have uc : U.card ≤ 2 := by
    have count := (taggedCount ho (!c)).trans five
    have e := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
    exact Finset.card_image_le.trans (by omega)
  have rc : R.card ≤ 4 := (Finset.card_union_le F U).trans (by omega)
  have inc : pencilDestinations K f c ⊆ R := Finset.filter_subset _ _
  obtain ⟨clients,mass⟩ := liftedDemand K ho pref c inc
  have count : 10 ≤ ∑ s ∈ R, n s := ten ▸ clients
  obtain ⟨h,hf,one⟩ : ∃ s ∈ F, n s ≤ 1 := by
    by_contra! many
    have le := (Finset.card_le_card (coreInFree K ho c)).trans (Split.twoClientUnionSize K f c F many)
    omega
  obtain ⟨total,single,three⟩ := saturatedFour (R := R) (L := n) rc (fun s _ => Split.clientsCapacity K ho c s) count
    (Finset.mem_union_left _ hf) one
  have pos (s) (sf : s ∈ F) : 0 < n s := by
    by_cases eq : s = h
    · subst s; omega
    · have e := three s (Finset.mem_erase.mpr ⟨eq,Finset.mem_union_left _ sf⟩)
      omega
  have om := allFreeActive K ho pref five c (by omega) pos
  have lo := Split.demandLower K ho pref (!c) 1 (fun p hp => Split.sevenBackup K ho om hp seven.ge)
  simp only [Bool.not_not,five,seven,Nat.mul_one] at lo
  have allSector (s) (sr : s ∈ R) : 3 ≤ (sector K c s).card := by
    by_cases eq : s = h
    · subst s
      have e := Finset.card_erase_add_one hf
      have cap := Finset.card_biUnion_le_card_mul (F.erase h) (sector K c) 6
        (fun t ht => activeSix K f c t (pos t (Finset.mem_erase.mp ht).2))
      have cover := Finset.card_le_card (coreInFree K ho c)
      change (core K.A K.B c).card ≤ (F.biUnion (sector K c)).card at cover
      have split : F.biUnion (sector K c) = sector K c h ∪ (F.erase h).biUnion (sector K c) := by
        conv_lhs => rw [← Finset.insert_erase hf,Finset.biUnion_insert]
      rw [split] at cover
      have u := cover.trans (Finset.card_union_le _ _)
      omega
    · have full := three s (Finset.mem_erase.mpr ⟨eq,sr⟩)
      have sub : L s ⊆ sector K c s := fun p hp => (Finset.mem_filter.mp hp).2.1
      have le : n s ≤ _ := Finset.card_le_card sub
      omega
  have cap := Finset.sum_le_sum (s := R) (fun s hs => largeSectorTargets K f c s (allSector s hs))
  change (∑ s ∈ R, (I s).card) ≤ ∑ s ∈ R, n s at cap
  change _ ≤ ∑ s ∈ R, (I s).card at mass
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.sevenTenFalse
