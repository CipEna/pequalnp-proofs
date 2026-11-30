import PEqualNP.Research.L_meta_8101.L_meta_8101_OwnerDemandRouting
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)

theorem eightElevenFalse (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    (c : Bool) (eleven : (core K.A K.B c).card = 11) (eight : (core K.A K.B (!c)).card = 8) : False := by
  classical
  let D := core K.A K.B c
  let F := freeFor K f c
  let U := unpairedCoreSigns K f c
  let P := pencilDestinations K f c
  let L := Split.clients K f c
  let n (s) := (L s).card
  let I (s) := (Split.incidences K f c s).card
  have om := elevenOmissions K ho pref five eleven.ge
  have fw : F.card ≤ 2 := fiveFreeWidth K ho pref five c
  have uw : U.card ≤ 3 := by
    have count := (taggedCount ho (!c)).trans five
    have e := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
    exact Finset.card_image_le.trans (by omega)
  have bound (s) : n s ≤ 3 := Split.clientsCapacity K ho c s
  have csub (s) : L s ⊆ sector K c s := fun p hp => (Finset.mem_filter.mp hp).2.1
  have sectorCap (s) : n s ≤ (sector K c s).card := Finset.card_le_card (csub s)
  have ds : P ⊆ F ∪ U := Finset.filter_subset _ _
  have size : D.card = 11 := eleven
  by_cases active : F ⊆ P
  · have fs := elevenActiveFree K ho pref five eleven.ge active
    obtain ⟨count,mass⟩ := liftedDemand K ho pref c ds
    rw [Finset.sum_union (freeOwnedDisjoint K f c)] at count mass
    change D.card ≤ (∑ s ∈ F, n s) + ∑ s ∈ U, n s at count
    change _ ≤ (∑ s ∈ F, I s) + ∑ s ∈ U, I s at mass
    have fn := incidenceCap F n 1 (fun s hs => (fs s hs).2)
    have un := incidenceCap U n 3 (fun s _ => bound s)
    have fsI (s) (hs : s ∈ F) : I s ≤ n s := largeSectorTargets K f c s (by have := (fs s hs).1; omega)
    have usI (s) (hs : s ∈ U) : I s ≤ n s := by
      have z := individualFloor (R := U) (n := n) (b := 3) (fun r _ => bound r) (by omega : 9 ≤ ∑ r ∈ U, n r) hs
      have own := sectorCap s
      exact largeSectorTargets K f c s (by omega)
    have fi := Finset.sum_le_sum fsI
    have ui := Finset.sum_le_sum usI
    have lo := Split.demandLower K ho pref (!c) 1 (fun p hp => Split.sevenBackup K ho om hp (by omega))
    simp only [Bool.not_not,eight,five,Nat.mul_one] at lo
    omega
  · obtain ⟨h,hf,out⟩ := Finset.not_subset.mp active
    let R := F.erase h ∪ U
    have inc : P ⊆ R := by
      intro s hs
      rcases Finset.mem_union.mp (ds hs) with sf|su
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun eq => out (eq ▸ hs),sf⟩)
      · exact Finset.mem_union_right _ su
    have er := Finset.card_erase_add_one hf
    have width : R.card ≤ 4 := (Finset.card_union_le _ _).trans (by omega)
    obtain ⟨cn,_⟩ := liftedDemand K ho pref c inc
    change D.card ≤ ∑ s ∈ R, n s at cn
    have rich (w) (wu : w ∈ extraOwners K f (!c)) : 2 ≤ (sector K (!(!c)) (f w)).card := by
      simp only [Bool.not_not]
      have sr : f w ∈ R := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w,wu,rfl⟩)
      have z := individualFloor (R := R) (n := n) (b := 3) (fun r _ => bound r) cn sr
      have b := sectorCap (f w)
      omega
    have need := richOwnersDemand K ho pref five om (by omega) rich
    simp only [Bool.not_not,eight] at need
    have pw := (Finset.card_le_card inc).trans width
    have pc := incidenceCap P n 3 (fun s _ => bound s)
    by_cases unique : (∑ s ∈ P, n s) ≤ D.card
    · have b := uniqueTotalBudget K ho pref om (by omega) unique
      change _ + 3*D.card ≤ 12*P.card at b
      omega
    · have lift := liftedDemand K ho pref c (R := P) Finset.Subset.rfl
      have per (s) (sp : s ∈ P) : I s ≤ n s := by
        have z := individualFloor (R := P) (n := n) (b := 3) (fun r _ => bound r) (by omega : 12 ≤ ∑ r ∈ P, n r) sp
        have own := sectorCap s
        exact largeSectorTargets K f c s (by omega)
      have hi := Finset.sum_le_sum per
      have m : _ ≤ ∑ s ∈ P, I s := lift.2
      omega

end Cached8101.Restricted
#print axioms Cached8101.Restricted.eightElevenFalse
