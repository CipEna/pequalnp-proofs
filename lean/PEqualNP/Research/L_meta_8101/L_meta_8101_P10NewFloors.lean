import PEqualNP.Research.L_meta_8101.L_meta_8101_P10SquareUniform
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10PureOnLarge
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10ThirteenComplete
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8TwelveClosure
namespace Cached8101.Cross
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns
theorem newFloors (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (c : Bool) :
    ((core K.A K.B c).card=9 → (core K.A K.B (!c)).card=10 →
      14≤edges (core K.A K.B c) (core K.A K.B (!c))) ∧
    (∀k, (paired f).card=k → (k=9 ∨ k=10) → (core K.A K.B c).card=k → (core K.A K.B (!c)).card=k →
      16≤edges (core K.A K.B c) (core K.A K.B (!c)) ∧ 2≤(pureSigns K f c).card ∧ 2≤(pureSigns K f (!c)).card) := by
  constructor
  · intro a b
    have min:=nineTenAtLeastThirteen K ho pref a b
    by_contra! low
    exact noThirteen K ho pref tight c a b (twoOnLargeCore K ho pref tight (!c) b.ge) (by omega)
  · intro k hk opts a b
    have counts (s) : (core K.A K.B s).card=k:=by
      by_cases eq : s=c
      · exact eq ▸ a
      · exact (boolOpposite (Ne.symm eq)) ▸ b
    have two (s) : 2≤(pureSigns K f s).card:=by
      rcases opts with rfl|rfl
      · exact (squareNinePastThirteen K ho pref tight s hk (counts s) (counts (!s))).2.1
      · exact twoOnLargeCore K ho pref tight s (counts s).ge (by omega)
    exact ⟨fullyTaggedAtLeastSixteen K ho pref tight hk opts counts two c,two c,two (!c)⟩
end Cached8101.Cross
#print axioms Cached8101.Cross.newFloors

