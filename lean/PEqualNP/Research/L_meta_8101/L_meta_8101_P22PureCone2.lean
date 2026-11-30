import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Scan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Raise
namespace Cached8101.Cross.BlockBudget.Front21.P22PureCone2
set_option maxRecDepth 65000
set_option maxHeartbeats 250000000
abbrev l:Params:=⟨9,11,6,1,1,0,0,3,4,1,⟨7,3,3,3⟩⟩
abbrev r:Params:=⟨11,9,6,2,0,1,0,4,3,2,⟨7,3,3,3⟩⟩
def W:Weigh:=⟨![-3,0,360,0,0],![20,39,0,0,0,0,25,7,4,0,0,0,63,10,20,26,12],0⟩
def priceW (a:Atom):Int:=(![-3,0,360,0,0] : Fin 5→Int) a.role - 20*(a.qty 0:Int) - 39*(a.qty 1:Int) - 25*(a.qty 6:Int) - 7*(a.qty 7:Int) + 4*(a.qty 8:Int) + 63*(a.qty 12:Int) + 10*(a.qty 13:Int) + 20*(a.qty 14:Int) - 26*(a.qty 15:Int) + 12*(a.qty 16:Int)
theorem costW (a:Atom):W.visibleBill 0 l a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passW:VisibleCheck W 0 l:=by
  intro a loc pos;rw [costW];apply of_decide_eq_true
  exact scanAll (m:=l) (pay:=fun a=>decide (0≤priceW a)) (by decide +kernel) a loc pos
def ds:List Caps:=[⟨7,3,3,3⟩]
def shape (d:Caps):SignedRow:=(6,1,2,⟨1,0,0⟩,d)
theorem sound (d:Caps) (inSet:d∈ds):visibleCase (leftModel 9 11 3 4 1 (shape d)) (rightModel 9 11 3 4 2 (shape d)):=by
  intro L R li ri lr rl
  have up:Raised d ⟨7,3,3,3⟩:=(by decide +kernel : ∀d∈ds,Raised d ⟨7,3,3,3⟩) _ inSet
  apply visiblePrices li ri W freeWeight lr rl
  · exact lowerVisible (c:=⟨7,3,3,3⟩) up passW
  · exact zeroWeight _
  · exact (by decide +kernel : ∀e∈ds,W.limit (leftModel 9 11 3 4 1 (shape e))+freeWeight.limit (rightModel 9 11 3 4 2 (shape e))<0) _ inSet
end Cached8101.Cross.BlockBudget.Front21.P22PureCone2
#print axioms Cached8101.Cross.BlockBudget.Front21.P22PureCone2.sound
