import PEqualNP.Research.L_meta_8101.L_meta_8101_P15ProjectedCuts9
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15ProjectedCuts10
namespace Cached8101.Cross.BlockBudget.P15Front
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1000000
def reduced (b:Nat):List Entry:=(entries b).filter fun q=>
  decide (q∉(if b=9 then P15ProjectedCuts9.cuts else P15ProjectedCuts10.cuts))
theorem explicitSquare:reduced 9=[(6,2,2,⟨0,0,0⟩,⟨6,3,3,2⟩)]:=by decide +kernel
theorem finiteCount:(reduced 9).length=1 ∧ (reduced 10).length=7 ∧ (reduced 9).Nodup ∧ (reduced 10).Nodup:=by decide +kernel
theorem reducedFront (K:Candidate) {f S c b} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (a:(core K.A K.B c).card=9) (bs:(core K.A K.B (!c)).card=b)
    (pick:b=9 ∨ b=10) (e:edges (core K.A K.B c) (core K.A K.B (!c))=b+5)
    (sort:b=9→(pureSigns K f c).card≤(pureSigns K f (!c)).card):
    ((paired f).card,(pureSigns K f c).card,(pureSigns K f (!c)).card,countTypes K f c,actual K f c)∈reduced b:=by
  have C:=stateAtFront K ho pref tight a bs pick e
  apply List.mem_filter.mpr;refine ⟨sharpFront K ho pref tight a bs pick e sort,decide_eq_true ?_⟩
  rcases pick with rfl|rfl
  · exact P15ProjectedCuts9.noCut C
  · exact P15ProjectedCuts10.noCut C
end Cached8101.Cross.BlockBudget.P15Front
#print axioms Cached8101.Cross.BlockBudget.P15Front.finiteCount
#print axioms Cached8101.Cross.BlockBudget.P15Front.reducedFront
