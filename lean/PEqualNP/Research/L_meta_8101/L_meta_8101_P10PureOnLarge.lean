import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101MatchedPencils
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10SquareFrontier
namespace Cached8101.Cross
open SixCore (core taggedInCore)
attribute [local irreducible] core near vertices pureSigns
theorem twoOnLargeCore (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (c)
    (size : 10≤(core K.A K.B c).card) (seven : 7≤(paired f).card) :
    2≤(pureSigns K f c).card := by
  obtain ⟨x,xt⟩:=Finset.card_pos.mp (show 0<(tagged f c).card by rw [taggedCount ho]; omega)
  obtain ⟨j,jp,_⟩:=corePureSign K ho (taggedInCore ho pref c xt)
  have pos : 0<(pureSigns K f c).card:=Finset.card_pos.mpr ⟨j,jp⟩
  by_contra! low
  obtain ⟨s,ss⟩:=Finset.card_eq_one.mp (show (pureSigns K f c).card=1 by omega)
  have le:=matchedUniqueNine K ho pref tight seven ss
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.twoOnLargeCore

