import PEqualNP.Research.L_meta_8101.L_meta_8101_RoutedTargetMass
import PEqualNP.Research.L_meta_8101.L_meta_8101_FourTargetsOnPencil
namespace Cached8101.Split
open SixCore (core coreMem taggedInCore)

theorem twelveDestinations (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (c : Bool) (large : 12 ≤ (core K.A K.B c).card) :
    (pencilDestinations K f c).card + 4 ≤ (core K.A K.B (!c)).card := by
  classical
  let F := freeFor K f c
  let U := unpairedCoreSigns K f c
  let P := pencilDestinations K f c
  have fw : F.card ≤ 2 := fiveFreeWidth K ho pref five c
  obtain ⟨s,hs,no⟩ : ∃ s ∈ F, ¬inOnePencilWithException K c s := by
    by_contra! all
    have le := (Finset.card_le_card (coreInFree K ho c)).trans (pencilUnionSize K c F all)
    omega
  have ps : P ⊆ F.erase s ∪ U := by
    intro j hj
    obtain ⟨dst,shape⟩ := Finset.mem_filter.mp hj
    rcases Finset.mem_union.mp dst with jf|ju
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun e => no (e ▸ shape),jf⟩)
    · exact Finset.mem_union_right _ ju
  have er := Finset.card_erase_add_one hs
  have width := (Finset.card_le_card ps).trans (Finset.card_union_le _ _)
  have extra : U.card ≤ (core K.A K.B (!c) \ tagged f (!c)).card := Finset.card_image_le
  have tags := (taggedCount ho (!c)).trans five
  have rem := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
  change P.card + 4 ≤ _
  omega

theorem sizeBudget (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (c : Bool) (large : 12 ≤ (core K.A K.B c).card) (r : Nat)
    (need : ∀ p ∈ core K.A K.B (!c), r ≤ (backupsOf K f (!c) p).card) :
    5 + (core K.A K.B (!c)).card*r + 5*(∑ s ∈ pencilDestinations K f c, (clients K f c s).card) + 72 ≤
      18*(core K.A K.B (!c)).card := by
  have small := twelveForcesNine K ho pref five (!c) (by simpa using large)
  obtain ⟨j,hj⟩ := singletonFreeOfTwelve K ho pref five (!c) (by simpa using large)
  have om := omissions K ho pref hj
  have tags := (taggedCount ho (!c)).trans five
  have pencil := corePencilsAtMostFour K ho pref (!c) om (by omega)
  have upper := weightedClientSum K ho pref c pencil (by omega)
  have lo := demandLower K ho pref (!c) r need
  simp only [Bool.not_not,five] at lo
  have maxSigns := twelveDestinations K ho pref five c large
  omega

theorem twelveNeedsNine (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (c : Bool) (large : 12 ≤ (core K.A K.B c).card) :
    (core K.A K.B (!c)).card = 9 ∧ (core K.A K.B c).card ≤ 13 ∧
      (∑ s ∈ pencilDestinations K f c, (clients K f c s).card) ≤ 13 := by
  have small := twelveForcesNine K ho pref five (!c) (by simpa using large)
  obtain ⟨j,hj⟩ := singletonFreeOfTwelve K ho pref five (!c) (by simpa using large)
  have om := omissions K ho pref hj
  have floor := (asymmetricFiveBounds K ho pref five).1 (!c)
  have inc := (Finset.card_le_card (routedCover K ho pref c)).trans Finset.card_biUnion_le
  have one := sizeBudget K ho pref five c large 1 (fun _ hp => sevenBackup K ho om hp floor)
  have nine : (core K.A K.B (!c)).card = 9 := by omega
  have tags := (taggedCount ho (!c)).trans five
  have two := sizeBudget K ho pref five c large 2 (fun _ hp =>
    (nineHasTwoBackups K ho pref om (by omega) hp (by omega)).ge)
  exact ⟨nine,by omega,by omega⟩
end Cached8101.Split
#print axioms Cached8101.Split.twelveNeedsNine
