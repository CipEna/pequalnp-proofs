import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Family8X9
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Family8X10
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11FrontierFloors
namespace Cached8101.Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1000000
theorem stateAtFront (K:Candidate) {f S c b} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (a:(core K.A K.B c).card=9) (bs:(core K.A K.B (!c)).card=b)
    (pick:b=9 ∨ b=10) (e:edges (core K.A K.B c) (core K.A K.B (!c))=b+5):
    State K f S c (paired f).card 9 b (pureSigns K f c).card (pureSigns K f (!c)).card (mixed K f c).card (actual K f c):=by
  obtain ⟨col,row⟩:=nextDegree K c a bs pick (by omega)
  exact ⟨ho,pref,tight,rfl,a,bs,rfl,rfl,rfl,rfl,col,row⟩
theorem eightAllFloor (K:Candidate) {f S c b} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (k:(paired f).card=8) (a:(core K.A K.B c).card=9)
    (bs:(core K.A K.B (!c)).card=b) (pick:b=9 ∨ b=10): b+6≤edges (core K.A K.B c) (core K.A K.B (!c)):=by
  have floor:=frontierFloors K ho pref tight c a
  have base:b+5≤edges (core K.A K.B c) (core K.A K.B (!c)):=by rcases pick with rfl|rfl;exact floor.1 bs;exact floor.2 bs
  by_contra! less
  have e:edges (core K.A K.B c) (core K.A K.B (!c))=b+5:=by omega
  have C:=stateAtFront K ho pref tight a bs pick e;rw [k] at C
  rcases pick with rfl|rfl
  · by_cases order:(pureSigns K f c).card≤(pureSigns K f (!c)).card
    · exact List.not_mem_nil (P15Family8X9.checked C order e)
    · apply List.not_mem_nil (P15Family8X9.checked C.flip (Nat.le_of_not_ge order) _)
      rw [Bool.not_not,symmetric];exact e
  · have row:=P15Family8X10.checked C e
    have nil (j l:Nat):P15Family8X10.rows j l=[]:=by unfold P15Family8X10.rows;split <;> rfl
    rw [nil] at row;exact List.not_mem_nil row
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.eightAllFloor
