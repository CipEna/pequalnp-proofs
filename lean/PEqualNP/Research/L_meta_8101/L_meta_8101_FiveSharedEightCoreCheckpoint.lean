import PEqualNP.Research.L_meta_8101.L_meta_8101_SevenNineEndpoint
import PEqualNP.Research.L_meta_8101.L_meta_8101_EightOwnedRoutes
namespace Cached8101
open SixCore (core coreMem taggedInCore)
theorem smallerCoreUniquePure (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5) {c}
    (ord : (core K.A K.B c).card ≤ (core K.A K.B (!c)).card) :
    (pureSigns K f c).card = 1 := by
  let a := (core K.A K.B c).card
  let b := (core K.A K.B (!c)).card
  have m := fiveAfterSevenNine K ho pref five c
  change (min a b,max a b) ∈ postSevenNinePairs at m
  rw [min_eq_left ord,max_eq_right ord,postSevenNineTable] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
  change a ≤ b at ord
  by_cases small : b = 8
  · have aa : a = 8 := by rcases m with m|m|m|m|m <;> omega
    simpa only [Bool.not_not] using Restricted.uniqueEightSquare K ho pref five (c := !c) small (by simpa only [Bool.not_not] using aa)
  · have big : 9 ≤ b := by rcases m with m|m|m|m|m <;> omega
    have lo : a ≤ 9 := by rcases m with m|m|m|m|m <;> omega
    simpa only [Bool.not_not] using Restricted.uniquePureAcrossLarge K ho pref five (c := !c) big (by simpa only [Bool.not_not] using lo)

def EightCoreConditions (K : Candidate) (f : V → OperandId 20) : Prop := ∀ c,
  let a := (core K.A K.B c).card
  let b := (core K.A K.B (!c)).card
  (min a b,max a b) ∈ postSevenNinePairs ∧
  (a ≤ b → (pureSigns K f c).card = 1) ∧
  (Split.Omissions K f (!c) → 8 ≤ b →
    ((core K.A K.B (!c)).filter fun w => 3 ≤ (Split.clients K f c (f w)).card).card ≤ 1) ∧
  (9 ≤ a → ∀ j h, Restricted.Frame K f c j h → 2 ≤ (sector K (!c) h).card →
    (core K.A K.B c ∩ vertices K.A K.B h).card ≤ 1 ∧
      (¬ Disjoint (core K.A K.B c) (vertices K.A K.B h) →
        ∃! e, e ∈ core K.A K.B c ∧ e ∉ vertices K.A K.B h ∧ sector K (!c) h ⊆ near e))

theorem fiveEightCoreConditions (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5) :
    EightCoreConditions K f := by
  intro c
  refine ⟨fiveAfterSevenNine K ho pref five c,smallerCoreUniquePure K ho pref five,Restricted.atMostOneTripleOwner K ho pref five,?_⟩
  intro large j h fr two
  have broad := Restricted.broadOfMixed K ho fr (Finset.card_pos.mp (by omega))
  exact ⟨Restricted.mixedMeetsAtMostOne K ho pref five broad large two,
    fun hit => Restricted.mixedCommonCenter K ho pref five broad large hit two⟩

theorem remainingAfterEightCore : CachedTarget ↔ ¬ ∃ (K : Candidate) (f : V → OperandId 20),
    (∀ v, Owns K.A K.B v (f v)) ∧ PrefersSingles K.A K.B f ∧ CapacityBounds K (paired f).card ∧
    (6 ≤ (paired f).card ∨ ((paired f).card = 5 ∧ FiveLayoutBounds K f ∧ EightCoreConditions K f)) := by
  rw [remainingAfterLayouts]
  constructor
  · rintro h ⟨K,f,ho,pref,cap,p⟩
    exact h ⟨K,f,ho,pref,cap,p.imp_right (fun ⟨five,lay,_⟩ => ⟨five,lay⟩)⟩
  · rintro h ⟨K,f,ho,pref,cap,p⟩
    exact h ⟨K,f,ho,pref,cap,p.imp_right (fun ⟨five,lay⟩ => ⟨five,lay,fiveEightCoreConditions K ho pref five⟩)⟩
end Cached8101
#print axioms Cached8101.remainingAfterEightCore
#print axioms Cached8101.postSevenNineOrderedCount

