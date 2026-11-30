import PEqualNP.Research.L_meta_8101.L_meta_8101_P23EightThree
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22SignedInventory
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenOnly
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open SixCore (core)
attribute [local irreducible] core paired pureSigns
def condition (K:Candidate) (f:V→OperandId 20):Prop:=∀c,(core K.A K.B c).card=9 →
  (core K.A K.B (!c)).card=11 → edges (core K.A K.B c) (core K.A K.B (!c))=16 →
  (paired f).card=7 ∧ ((pureSigns K f c).card,(pureSigns K f (!c)).card)∈([(2,2),(2,3)]:List (Nat×Nat))
theorem seven {K f S} (o:∀v,Owns K.A K.B v (f v)) (p:PrefersSingles K.A K.B f)
    (t:Matching.TightSet K (paired f).card S):condition K f:=by
  intro c a b e
  have inv:=P22SignedInventory.elevenInventory o p t a b e
  rcases actualSixWindow o p t c a b e with k|k
  · rw [k] at inv;exact ⟨k,inv⟩
  · have eq:=((P22SignedInventory.refined o p t c a e).2 b).2 k
    exact (P23EightThree.excluded o p t k a b e (congrArg Prod.fst eq) (congrArg Prod.snd eq)).elim
theorem remainingFamilyCount:
    ((List.range 11).map (fun k=>(P22SignedInventory.tenPairs k).length+(if k=7 then 2 else 0)+(P21FamiliesFinalCompanion.win10x10 k).length)).sum=16:=by decide +kernel
end Cached8101.Cross.BlockBudget.Front21.P23SevenOnly
#print axioms Cached8101.Cross.BlockBudget.Front21.P23SevenOnly.seven
#print axioms Cached8101.Cross.BlockBudget.Front21.P23SevenOnly.remainingFamilyCount
