import PEqualNP.Research.L_meta_8101.L_meta_8101_P10NearTickets
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10NewFloors
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
open LinearBudget
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 600000
theorem nineAgainstTwelve {A B : Finset V} {c} (ap : A⊆sameColor c) (bp : B⊆sameColor (!c))
    (a : A.card=9) (b : 12≤B.card) : 17≤edges A B := by
  obtain ⟨C,sub,sz⟩:=Finset.exists_subset_card_eq b
  have ff:=feasibleOf ap (sub.trans bp)
  have cut:=ff.2 1 3
  rw [a,sz] at cut
  change 1*edges A C+3*(45-edges A C)≤102 at cut
  have mono : edges A C≤edges A B:=edgesMono (Finset.Subset.refl A) sub
  omega

theorem nineSharedFloor (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (c)
    (k : (paired f).card=9) (a : (core K.A K.B c).card=9) :
    16≤edges (core K.A K.B c) (core K.A K.B (!c)) := by
  let A:=core K.A K.B c; let B:=core K.A K.B (!c)
  have b : 9≤B.card:=by
    have t:=Finset.card_le_card (taggedInCore ho pref (!c))
    rwa [taggedCount ho,k] at t
  by_cases large : 12≤B.card
  · exact (by decide : 16≤17).trans (nineAgainstTwelve
      (fun _ hm => mem_sameColor.mpr (coreMem.mp hm).1)
      (fun _ hm => mem_sameColor.mpr (coreMem.mp hm).1) a large)
  by_cases equal : B.card=9
  · exact ((newFloors K ho pref tight c).2 9 k (Or.inl rfl) a equal).1
  have big : 10≤B.card:=by omega
  have q:=twoOnLargeCore K ho pref tight (!c) big (by omega)
  obtain ⟨x,xt⟩:=Finset.card_pos.mp (show 0<(tagged f c).card by rw [taggedCount ho,k]; decide)
  obtain ⟨j,jp,_⟩:=corePureSign K ho (taggedInCore ho pref c xt)
  have pos : 1≤(pureSigns K f c).card:=Finset.card_pos.mpr ⟨j,jp⟩
  have parts:=(partsCount K ho c).trans k
  have tk : Ticket 9 9 B.card (pureSigns K f c).card (pureSigns K f (!c)).card (mixed K f c).card 5 5 0 15 15:=by
    rcases (show B.card=10 ∨ B.card=11 by omega) with size|size
    · rw [size]; exact nearTickets10 pos q parts
    · rw [size]; exact nearTickets11 pos q parts
  by_contra! low
  change edges A B<16 at low
  have limit : edges A B≤15:=by omega
  have tags:=(edgesMono (taggedInCore ho pref c) (taggedInCore ho pref (!c))).trans limit
  exact reject K ho pref tight c tk k a rfl rfl rfl rfl (fun y _ => maxDegree _ y)
    (fun y _ => maxDegree _ y) (Nat.zero_le _) tags limit
end Cached8101.Cross
#print axioms Cached8101.Cross.nineAgainstTwelve
#print axioms Cached8101.Cross.nineSharedFloor

