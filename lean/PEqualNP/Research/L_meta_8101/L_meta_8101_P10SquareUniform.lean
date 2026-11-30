import PEqualNP.Research.L_meta_8101.L_meta_8101_P10SquareCertificates
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10SquareFrontier
namespace Cached8101.Cross
open SixCore (core taggedInCore)
open LinearBudget
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 800000

theorem fullyTaggedAtLeastSixteen (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) {k : Nat}
    (hk : (paired f).card=k) (kk : k=9 ∨ k=10)
    (count : ∀c,(core K.A K.B c).card=k) (two : ∀c,2≤(pureSigns K f c).card) (c : Bool) :
    16≤edges (core K.A K.B c) (core K.A K.B (!c)) := by
  have solve (d : Bool) (sorted : (pureSigns K f d).card≤(pureSigns K f (!d)).card)
      (bound : edges (core K.A K.B d) (core K.A K.B (!d))≤15) : False:=by
    have parts:=(partsCount K ho d).trans hk
    have bt : edges (tagged f d) (tagged f (!d))≤15 := (edgesMono (taggedInCore ho pref d) (taggedInCore ho pref (!d))).trans bound
    have tk : Ticket k k k (pureSigns K f d).card (pureSigns K f (!d)).card (mixed K f d).card 5 5 0 15 15:=by
      rcases kk with rfl|rfl
      · exact tickets9 (two d) sorted parts
      · exact tickets10 (two d) sorted parts
    exact reject K ho pref tight d tk hk (count d) (count (!d)) rfl rfl rfl (fun y _ => maxDegree _ y)
      (fun y _ => maxDegree _ y) (Nat.zero_le _) bt bound
  by_contra! low
  by_cases sorted : (pureSigns K f c).card≤(pureSigns K f (!c)).card
  · exact solve c sorted (by omega)
  · apply solve (!c)
    · rw [Bool.not_not]; omega
    · rw [Bool.not_not,symmetric]; omega

end Cached8101.Cross
#print axioms Cached8101.Cross.fullyTaggedAtLeastSixteen

