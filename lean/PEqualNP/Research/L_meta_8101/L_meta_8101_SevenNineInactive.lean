import PEqualNP.Research.L_meta_8101.L_meta_8101_MixedBackupDemand
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
theorem sevenNineActivePure (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c k j h} (fr : Frame K f c k h) (other : Frame K f (!c) j h)
    (nine : (core K.A K.B c).card = 9) (seven : (core K.A K.B (!c)).card = 7) :
    0 < (Split.clients K f c k).card := by
  classical
  let F := freeFor K f c
  let U := unpairedCoreSigns K f c
  let P := F ∪ U
  let R := P.erase k
  let L := Split.clients K f c
  let n (s) := (L s).card
  let m (s) := (Split.incidences K f c s).card
  by_contra! zero
  have dead : L k = ∅ := Finset.card_eq_zero.mp (by change (Split.clients K f c k).card = 0; omega)
  have dn : n k = 0 := by simp [n,dead]
  have dm : m k = 0 := by change ((L k).sigma _).card = 0; simp [dead]
  have kp : k ∈ P := Finset.mem_union_left _ (pureSubsetFree fr.jp)
  have ds : pencilDestinations K f c ⊆ P := Finset.filter_subset _ _
  obtain ⟨load,mass⟩ := liftedDemand K ho pref c ds
  change (core K.A K.B c).card ≤ ∑ s ∈ P, n s at load
  change _ ≤ ∑ s ∈ P, m s at mass
  have widths := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
  have tags := (taggedCount ho (!c)).trans five
  have uc : U.card ≤ 2 := Finset.card_image_le.trans (by omega)
  have fc : F.card ≤ 2 := fiveFreeWidth K ho pref five c
  have pc : P.card ≤ F.card + U.card := Finset.card_union_le _ _
  have rs : R.card + 1 = P.card := Finset.card_erase_add_one kp
  have ec : (∑ s ∈ R, n s) + n k = _ := Finset.sum_erase_add P n kp
  have em : (∑ s ∈ R, m s) + m k = _ := Finset.sum_erase_add P m kp
  have cap (s) (_ : s ∈ R) : n s ≤ 3 := Split.clientsCapacity K ho c s
  have le := incidenceCap R n 3 cap
  have nineR : 9 ≤ ∑ s ∈ R, n s := by omega
  have full (s) (sr : s ∈ R) : 3 ≤ n s := by
    have floor := individualFloor cap nineR sr
    omega
  have sec (s) (sr : s ∈ R) : 3 ≤ (sector K c s).card := (full s sr).trans
    (Finset.card_le_card (show L s ⊆ sector K c s from fun p hp => (Finset.mem_filter.mp hp).2.1))
  have lim := Finset.sum_le_sum (fun s (sr : s ∈ R) => largeSectorTargets K f c s (sec s sr))
  change (∑ s ∈ R, m s) ≤ ∑ s ∈ R, n s at lim
  have hr : h ∈ R := by
    by_contra absent
    have sub : R ⊆ U := by
      intro t tr
      obtain ⟨tk,tp⟩ := Finset.mem_erase.mp tr
      rcases Finset.mem_union.mp tp with tf|tu
      · rcases fr.free t tf with eq|eq
        · exact (tk eq).elim
        · exact (absent (eq ▸ tr)).elim
      · exact tu
    have b := Finset.card_le_card sub
    omega
  have wide := sec h hr
  have hm : (sector K (!(!c)) h).Nonempty := by
    simp only [Bool.not_not]
    exact Finset.card_pos.mp (by omega)
  have demand := mixedBackupDemand K ho pref (broadOfMixed K ho other hm) seven.ge (by simp only [Bool.not_not]; omega)
  simp only [Bool.not_not,five,seven] at demand
  omega

theorem sevenNineTwoPure (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c} (nine : (core K.A K.B c).card = 9) (seven : (core K.A K.B (!c)).card = 7) :
    2 ≤ (pureSigns K f c).card := by
  classical
  obtain ⟨k,j,h,fr,other⟩ := frames K ho pref five c
  have act := sevenNineActivePure K ho pref five fr other nine seven
  by_contra! few
  have pos := Finset.card_pos.mpr (pureNonempty K ho pref five c)
  obtain ⟨i,single⟩ := Finset.card_eq_one.mp (show (pureSigns K f c).card = 1 by omega)
  have ki := Finset.mem_singleton.mp (single ▸ fr.jp)
  have sub : core K.A K.B c ⊆ sector K c k := by
    intro p pd
    obtain ⟨t,tp,_,hit⟩ := corePureSign K ho pd
    exact ((Finset.mem_singleton.mp (single ▸ tp)).trans ki.symm) ▸ hit
  have b := (Finset.card_le_card sub).trans (activeSix K f c k act)
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.sevenNineTwoPure

