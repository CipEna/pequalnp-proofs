import PEqualNP.Research.L_meta_8101.L_meta_8101_TwelveLabelGeometry
namespace Cached8101.Split
open SixCore (core coreMem taggedInCore)

theorem labelScore (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (om : Omissions K f (!c)) (tags : 4 ≤ (tagged f (!c)).card)
    (nine : 9 ≤ (core K.A K.B (!c)).card) (s : OperandId 20) :
    (incidences K f c s).card + (clients K f c s).card + 2*(tagClients K f c s).card ≤
      8 + 4*(if s ∈ unpairedCoreSigns K f c then 0 else 1) + (heavy K f c s).card := by
  classical
  let L := clients K f c s
  let S := sector K c s
  let Y := targets K f c s
  let T := tagClients K f c s
  let H := heavy K f c s
  let I := (incidences K f c s).card
  let U := unpairedCoreSigns K f c
  let t (p : V) := if p ∈ T then 1 else 0
  let h (p : V) := if p ∈ H then 1 else 0
  have inc : L ⊆ S := fun p hp => (Finset.mem_filter.mp hp).2.1
  have tl : T ⊆ L := Finset.inter_subset_left
  have hl : H ⊆ L := Finset.filter_subset _ _
  have n := Finset.card_le_card inc
  have tc := Finset.card_le_card tl
  have three : L.card ≤ 3 := clientsCapacity K ho c s
  have ti : T.card = ∑ p ∈ L, t p := Finset.card_eq_sum_ite tl
  have hi : H.card = ∑ p ∈ L, h p := Finset.card_eq_sum_ite hl
  have ii : I = ∑ p ∈ L, (Y p).card := Finset.card_sigma _ _
  have add : I + 2*T.card = ∑ p ∈ L, ((Y p).card + 2*t p) := by
    rw [ii,ti,Finset.sum_add_distrib,Finset.mul_sum]
  have yt (p) : Y p ⊆ coreClients K f (!c) p := Finset.filter_subset _ _
  have yt1 (p) (pt : p ∈ T) : (Y p).card ≤ 1 :=
    (Finset.card_le_card (yt p)).trans (tagTargetCap K ho (Finset.mem_inter.mp pt).2)
  change I + L.card + 2*T.card ≤ 8 + 4*(if s ∈ U then 0 else 1) + H.card
  by_cases full : L.card = 3
  · have per (p) (hp : p ∈ L) : (Y p).card ≤ 1 := by
      have er := Finset.card_erase_add_one (inc hp)
      apply targetsSmall K f c s p
      change 2 ≤ (S.erase p).card
      omega
    have le : I ≤ L.card := ii.trans_le (by simpa using Finset.sum_le_sum per)
    by_cases own : s ∈ U
    · have tt : T.card ≤ 1 := ownedTriplesOneTag K ho pref om tags nine own (by change 3 ≤ L.card; omega)
      simp only [if_pos own]
      omega
    · simp only [if_neg own]
      omega
  by_cases two : L.card = 2
  · have per (p) (hp : p ∈ L) : (Y p).card + 2*t p ≤ 3 + h p := by
      by_cases pt : p ∈ T
      · have b := yt1 p pt
        simp only [t,if_pos pt]
        omega
      have er := Finset.card_erase_add_one (inc hp)
      have cap := targetsFour K f c s p (corePencilsAtMostFour K ho pref (!c) om tags)
        (by change 1 ≤ (S.erase p).card; omega)
      change (Y p).card ≤ 4 at cap
      by_cases large : 4 ≤ (Y p).card
      · have ph : p ∈ H := Finset.mem_filter.mpr ⟨hp,two,large⟩
        simp [t,h,pt,ph]; omega
      · simp only [t,if_neg pt]
        omega
    have le := Finset.sum_le_sum per
    rw [← add,Finset.sum_add_distrib,← hi] at le
    simp only [Finset.sum_const,smul_eq_mul] at le
    omega
  have per (p) (hp : p ∈ L) : (Y p).card + 2*t p ≤ 7 := by
    by_cases pt : p ∈ T
    · have b := yt1 p pt
      simp only [t,if_pos pt]
      omega
    have pd := (Finset.mem_filter.mp hp).1
    have nt : p ∉ tagged f c := fun tt => pt (Finset.mem_inter.mpr ⟨hp,tt⟩)
    have pu : p ∈ extraOwners K f (!(!c)) := by
      rw [Bool.not_not]
      exact Finset.mem_sdiff.mpr ⟨pd,nt⟩
    have b := (Finset.card_le_card (yt p)).trans (sevenClientCap K ho pref om tags pu nine)
    simpa [t,pt] using b
  have le := Finset.sum_le_sum per
  rw [← add] at le
  simp only [Finset.sum_const,smul_eq_mul] at le
  omega
end Cached8101.Split
#print axioms Cached8101.Split.labelScore
