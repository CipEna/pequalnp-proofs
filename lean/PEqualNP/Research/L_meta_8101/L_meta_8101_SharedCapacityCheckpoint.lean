import PEqualNP.Research.L_meta_8101.L_meta_8101_BackupPencilTradeoff

namespace Cached8101
open SixCore (core coreMem taggedInCore)

/-- Necessary size inequalities for each orientation of the two colors. -/
def CapacityBounds (K : Candidate) (k : Nat) : Prop :=
  ∀ c, let a := (core K.A K.B c).card
       let b := (core K.A K.B (!c)).card
       k ≤ a ∧ a ≤ 21 ∧ a + 9 ≤ 3*b ∧
       (4*(k-3)+1 < a → a+11 ≤ 3*b) ∧
       (5*(k-3)+1 < a → a+12 ≤ 3*b)

theorem capacityBounds (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (lo : 5 ≤ (paired f).card) : CapacityBounds K (paired f).card := by
  intro c
  have floor (d : Bool) : (paired f).card ≤ (core K.A K.B d).card := by
    rw [← taggedCount ho d]
    exact Finset.card_le_card (taggedInCore ho pref d)
  have ceil : (core K.A K.B c).card ≤ 21 := by
    have sub : core K.A K.B c ⊆ sameColor c := fun p hp => mem_sameColor.mpr (coreMem.mp hp).1
    have n : ∀ d : Bool, (sameColor d).card = 21 := by decide
    exact (Finset.card_le_card sub).trans_eq (n c)
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (core K.A K.B (!c)).card by have := floor (!c); omega)
  obtain ⟨s,hs,_,_⟩ := corePureSign K ho hp
  have pos := Finset.card_pos.mpr ⟨s,hs⟩
  have parts := freePartition K f c
  have total : (unusedSigns f).card + 2 = (paired f).card := sharedUnusedCount ho
  have width : (freeFor K f c).card ≤ (paired f).card - 3 := by omega
  have cap := Split.allSharedCapacity K ho pref c
  obtain ⟨first,second⟩ := Split.largePenalties K ho pref c
  refine ⟨floor c,ceil,by omega,?_,?_⟩
  · intro large
    have b := first (by omega)
    omega
  · intro large
    have b := second (by omega)
    omega

theorem fiveAbsoluteFifteen (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (c : Bool) : (core K.A K.B c).card ≤ 15 := by
  by_cases large : 12 ≤ (core K.A K.B c).card
  · have small := Split.twelveForcesNine K ho pref five (!c) (by simpa using large)
    have b := Split.twelveCapacity K ho pref five c large
    omega
  · omega

theorem remainingAfterSharedCapacity : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20),
    (∀ v, Owns K.A K.B v (f v)) ∧ PrefersSingles K.A K.B f ∧ CapacityBounds K (paired f).card ∧
    (6 ≤ (paired f).card ∨ ((paired f).card = 5 ∧ AsymmetricFiveBounds K ∧
      ∀ c, 12 ≤ (core K.A K.B (!c)).card → (core K.A K.B c).card ≤ 9)) := by
  rw [fiveSharedRemainder]
  constructor
  · rintro none ⟨K,f,ho,pref,_,r⟩
    apply none
    rcases r with h|⟨h,_⟩ <;> exact ⟨K,f,ho,pref,by omega⟩
  · rintro none ⟨K,f,ho,pref,lo⟩
    apply none
    refine ⟨K,f,ho,pref,capacityBounds K ho pref lo,?_⟩
    by_cases five : (paired f).card = 5
    · exact .inr ⟨five,asymmetricFiveBounds K ho pref five,Split.twelveForcesNine K ho pref five⟩
    · exact .inl (by omega)
end Cached8101
#print axioms Cached8101.capacityBounds
#print axioms Cached8101.fiveAbsoluteFifteen
#print axioms Cached8101.remainingAfterSharedCapacity
