import PEqualNP.Research.L_meta_8101.L_meta_8101_NO9AllInputs
import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101NineWindow
namespace Cached8101
open SixCore (core)

def NineClauseConflict : Prop := ∀ v : Nat → Prop, NO9Trace.Inputs v → False

theorem nineTenFromConflict (checked : NineClauseConflict) (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c} (small : (core K.A K.B c).card = 9) (big : (core K.A K.B (!c)).card = 10) : False := by
  obtain ⟨w⟩ := Restricted.nineTenWindow K ho pref five small big
  obtain ⟨I⟩ := Restricted.indexWindow w
  exact checked (NO9Trace.value I) (NO9Trace.inputs I)

theorem nineSquareIfChecked (checked : NineClauseConflict) (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5) :
    ∀ c, (core K.A K.B c).card = 9 := by
  intro c
  let a := (core K.A K.B c).card
  let b := (core K.A K.B (!c)).card
  have tab := finalNineTable K ho pref five c
  change (min a b,max a b) ∈ finalNinePairs at tab
  simp only [finalNinePairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at tab
  change a = 9
  by_contra bad
  have aa : a = 10 := by rcases tab with h|h <;> omega
  have bb : b = 9 := by rcases tab with h|h <;> omega
  exact nineTenFromConflict checked K ho pref five bb (by simpa only [Bool.not_not] using aa)
end Cached8101
#print axioms Cached8101.nineTenFromConflict
#print axioms Cached8101.nineSquareIfChecked
