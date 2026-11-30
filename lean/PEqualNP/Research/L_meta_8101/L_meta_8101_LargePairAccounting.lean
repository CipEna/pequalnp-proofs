import PEqualNP.Research.L_meta_8101.L_meta_8101_TwoLargeIsolated
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)

private theorem countByColumn {α β : Type} [DecidableEq α] [DecidableEq β] (P : Finset α) (Q : Finset β)
    (R : α → β → Prop) [DecidableRel R] :
    (∑ p ∈ P, (Q.filter (R p)).card) = ∑ w ∈ Q, (P.filter (fun p => R p w)).card := by
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  exact Finset.sum_comm

theorem noTwoLarge (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (c : Bool)
    (large : 10 ≤ (core K.A K.B c).card) (other : 10 ≤ (core K.A K.B (!c)).card) : False := by
  classical
  obtain ⟨p,iso⟩ := hasIsolated K ho pref five c large other
  obtain ⟨w,opp⟩ := hasIsolated K ho pref five (!c) other (by simpa only [Bool.not_not] using large)
  let D := (core K.A K.B c).erase p
  let E := (core K.A K.B (!c)).erase w
  let U := extraOwners K f (!c)
  let L (s : V) := D.filter (fun x => x ∈ vertices K.A K.B (f s))
  have ed : D.card + 1 = (core K.A K.B c).card := Finset.card_erase_add_one (Finset.mem_sdiff.mp iso.unpaired).1
  have ee : E.card + 1 = (core K.A K.B (!c)).card := Finset.card_erase_add_one (Finset.mem_sdiff.mp opp.unpaired).1
  have tc := (taggedCount ho (!c)).trans five
  have cnt : U.card + (tagged f (!c)).card = (core K.A K.B (!c)).card := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
  have wu : w ∈ U := opp.unpaired
  have erased := Finset.card_erase_add_one wu
  have spec (x) (xd : x ∈ D) := rowNeedsTwo K ho pref iso.clean.sub iso.clean.rows iso.clean.tags
    (by change 9 ≤ D.card; omega) (iso.clean.sub xd) (iso.clean.rows x xd)
  have total : D.card * 2 = ∑ s ∈ U, (L s).card := calc
    _ = ∑ _x ∈ D, 2 := by simp
    _ = ∑ x ∈ D, (backupsOf K f c x).card := Finset.sum_congr rfl (fun x hx => (spec x hx).symm)
    _ = _ := countByColumn D U (fun x s => x ∈ vertices K.A K.B (f s))
  have loc (s) : L s ⊆ sector K c (f s) := by
    intro x hx
    obtain ⟨xd,hit⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_inter.mpr ⟨hit,mem_sameColor.mpr (coreMem.mp (iso.clean.sub xd)).1⟩
  have part := Finset.sum_erase_add U (fun s => (L s).card) wu
  have single : (L w).card ≤ 1 := (Finset.card_le_card (loc w)).trans (by simpa only [Bool.not_not] using opp.thin)
  have rest (s) (hs : s ∈ U.erase w) : s ∈ E :=
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hs).1,(Finset.mem_sdiff.mp (Finset.mem_erase.mp hs).2).1⟩
  by_cases big : 10 ≤ E.card
  · have cap (s) (hs : s ∈ U.erase w) : (L s).card ≤ 1 := by
      have thin := extraThin K ho pref opp.clean (rest s hs) big
      exact (Finset.card_le_card (loc s)).trans (by simpa only [Bool.not_not] using thin)
    have b := Finset.sum_le_sum cap
    simp only [Finset.sum_const,smul_eq_mul,Nat.mul_one] at b
    have lim := fiveBothEleven K ho pref five (!c)
    omega
  · have cap (s) (hs : s ∈ U.erase w) : (L s).card ≤ 4 := by
      obtain ⟨q,line⟩ := extraPencil K ho pref opp.clean (rest s hs) (by change 9 ≤ E.card; omega)
      simp only [Bool.not_not] at line
      have incl : L s ⊆ near q ∩ D := fun x hx => Finset.mem_inter.mpr ⟨line (loc s hx),(Finset.mem_filter.mp hx).1⟩
      exact (Finset.card_le_card incl).trans (corePencilsAtMostFour K ho pref c iso.clean.sub iso.clean.rows iso.clean.tags q)
    have b := Finset.sum_le_sum cap
    simp only [Finset.sum_const,smul_eq_mul] at b
    omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.noTwoLarge
