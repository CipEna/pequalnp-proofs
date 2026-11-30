import PEqualNP.Research.L_meta_8101.L_meta_8101_P15ReducedFront
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15SquareSixClosed
namespace Cached8101.Cross.BlockBudget.P15Front
open SixCore (core)
attribute [local irreducible] core vertices near pureSigns tagged fringe paired countTypes actual mixed
set_option maxHeartbeats 1000000
theorem sortedSquareImpossible {K f S c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (order:(pureSigns K f c).card≤(pureSigns K f (!c)).card) (e:edges (core K.A K.B c) (core K.A K.B (!c))=14):False:=by
  have C:=stateAtFront K ho pref tight a b (Or.inl rfl) e
  have comb:=reducedFront K ho pref tight a b (Or.inl rfl) e (fun _=>order)
  rw [explicitSquare,List.mem_singleton] at comb
  simp only [Prod.mk.injEq] at comb
  obtain ⟨k,p,q,_,D⟩:=comb
  have part:=partsCount K ho c;rw [k,p,q] at part
  have z:(mixed K f c).card=0:=by omega
  rw [k,p,q,z,D] at C
  exact SquareSix.closed C
theorem squareFloor (K:Candidate) {f S c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9):
    15≤edges (core K.A K.B c) (core K.A K.B (!c)):=by
  have fl:=((frontierFloors K ho pref tight c a).1 b)
  by_contra! low
  have e:edges (core K.A K.B c) (core K.A K.B (!c))=14:=by omega
  by_cases order:(pureSigns K f c).card≤(pureSigns K f (!c)).card
  · exact sortedSquareImpossible ho pref tight a b order e
  · apply sortedSquareImpossible ho pref tight b (by simpa only [Bool.not_not] using a)
    · simp only [Bool.not_not];omega
    · rw [Bool.not_not,symmetric];exact e
end Cached8101.Cross.BlockBudget.P15Front
#print axioms Cached8101.Cross.BlockBudget.P15Front.squareFloor
