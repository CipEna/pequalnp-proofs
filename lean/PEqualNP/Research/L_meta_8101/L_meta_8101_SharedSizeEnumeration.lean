import PEqualNP.Research.L_meta_8101.L_meta_8101_SharedCapacityCheckpoint
namespace Cached8101
open SixCore (core)

/-- The two colors are ordered for this count. -/
def sizeTest (k a b : Nat) : Bool :=
  decide (k ≤ a ∧ a ≤ 21 ∧ a+9 ≤ 3*b ∧
    (4*(k-3)+1 < a → a+11 ≤ 3*b) ∧ (5*(k-3)+1 < a → a+12 ≤ 3*b))

def fiveTest (a b : Nat) : Bool :=
  sizeTest 5 a b && sizeTest 5 b a &&
  decide (7 ≤ a ∧ 7 ≤ b ∧ (a ≤ 11 ∨ b ≤ 11) ∧
    (a=7 → 9 ≤ b ∧ b ≤ 14) ∧ (b=7 → 9 ≤ a ∧ a ≤ 14) ∧
    (a=8 → b ≤ 19) ∧ (b=8 → a ≤ 19) ∧
    (12 ≤ b → a ≤ 9) ∧ (12 ≤ a → b ≤ 9))

def fivePairs : List (Nat × Nat) :=
  [(7,9),(7,10),(8,8),(8,9),(8,10),(8,11),(8,12),
   (9,9),(9,10),(9,11),(9,12),(9,13),(9,14),(9,15),
   (10,10),(10,11),(11,11)]

/-- This table only claims compatibility with the proved numerical conditions. -/
theorem exactFiveTable : ∀ a b : Fin 22, fiveTest a.val b.val =
    decide ((min a.val b.val,max a.val b.val) ∈ fivePairs) := by decide

theorem fivePairMembership (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) (c : Bool) :
    let a := (core K.A K.B c).card
    let b := (core K.A K.B (!c)).card
    (min a b,max a b) ∈ fivePairs := by
  obtain ⟨flo,low,sev,eig⟩ := asymmetricFiveBounds K ho pref five
  have cap := capacityBounds K ho pref (by omega)
  rw [five] at cap
  let a := (core K.A K.B c).card
  let b := (core K.A K.B (!c)).card
  have ab := cap c
  have ba := cap (!c)
  simp only [Bool.not_not] at ba
  change 5 ≤ a ∧ a ≤ 21 ∧ _ at ab
  change 5 ≤ b ∧ b ≤ 21 ∧ _ at ba
  have d : a ≤ 11 ∨ b ≤ 11 := by
    obtain ⟨d,hd⟩ := low
    by_cases eq : c = d
    · rw [← eq] at hd
      exact .inl hd
    · rw [boolOpposite eq] at hd
      exact .inr hd
  have b7 := sev (!c)
  have b8 := eig (!c)
  have b12 := Split.twelveForcesNine K ho pref five (!c)
  simp only [Bool.not_not] at b7 b8 b12
  have fits : fiveTest a b = true := by
    simp only [fiveTest,sizeTest,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨ab,ba⟩,flo c,flo (!c),d,sev c,b7,eig c,b8,Split.twelveForcesNine K ho pref five c,b12⟩
  have tab := exactFiveTable (⟨a,by omega⟩ : Fin 22) (⟨b,by omega⟩ : Fin 22)
  exact of_decide_eq_true (tab.symm.trans fits)

def countPairs (p : Nat → Nat → Bool) : Nat := Id.run do
  let mut n := 0
  for a in List.range 22 do
    for b in List.range 22 do
      if p a b then n := n+1
  return n

set_option maxRecDepth 4096 in
theorem fiveOrderedCount : countPairs fiveTest = 30 := by decide

/-- Counts by k, starting at k=6. This counts size triples only. -/
def largerCounts := (List.range 16).map fun j =>
  countPairs fun a b => sizeTest (6+j) a b && sizeTest (6+j) b a

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem largerOrderedCounts : largerCounts =
    [182,183,178,163,144,121,100,81,64,49,36,25,16,9,4,1] := by decide
end Cached8101
#print axioms Cached8101.fivePairMembership
#print axioms Cached8101.fiveOrderedCount
#print axioms Cached8101.largerOrderedCounts
