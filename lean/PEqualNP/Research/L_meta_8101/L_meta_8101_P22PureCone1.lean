import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Scan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Raise
namespace Cached8101.Cross.BlockBudget.Front21.P22PureCone1
set_option maxRecDepth 65000
set_option maxHeartbeats 250000000
abbrev l:Params:=⟨9,11,6,1,0,0,1,3,4,1,⟨9,4,8,3⟩⟩
abbrev r:Params:=⟨11,9,6,2,0,0,1,4,3,2,⟨9,8,4,3⟩⟩
def W:Weigh:=⟨![-252,0,0,0,-20],![2,0,0,0,0,0,20,17,0,0,0,0,0,0,42,0,60],0⟩
def priceW (a:Atom):Int:=(![-252,0,0,0,-20] : Fin 5→Int) a.role - 2*(a.qty 0:Int) - 20*(a.qty 6:Int) - 17*(a.qty 7:Int) + 42*(a.qty 14:Int) + 60*(a.qty 16:Int)
theorem costW (a:Atom):W.visibleBill 0 l a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passW:VisibleCheck W 0 l:=by
  intro a loc pos;rw [costW];apply of_decide_eq_true
  exact scanAll (m:=l) (pay:=fun a=>decide (0≤priceW a)) (by decide +kernel) a loc pos
def ds:List Caps:=[⟨5,2,7,2⟩,⟨5,2,8,1⟩,⟨5,3,7,1⟩,⟨5,3,8,0⟩,⟨5,4,7,0⟩,⟨6,1,6,3⟩,⟨6,1,7,2⟩,⟨6,2,6,2⟩,⟨6,2,7,1⟩,⟨6,2,8,0⟩,⟨6,3,6,1⟩,⟨6,3,7,0⟩,⟨6,4,6,0⟩,⟨7,1,5,3⟩,⟨7,1,6,2⟩,⟨7,1,7,1⟩,⟨7,2,5,2⟩,⟨7,2,6,1⟩,⟨7,2,7,0⟩,⟨7,3,5,1⟩,⟨7,3,6,0⟩,⟨8,1,4,3⟩,⟨8,1,5,2⟩,⟨8,1,6,1⟩,⟨8,2,4,2⟩,⟨8,2,5,1⟩,⟨8,2,6,0⟩,⟨9,1,4,2⟩]
def shape (d:Caps):SignedRow:=(6,1,2,⟨0,0,1⟩,d)
theorem sound (d:Caps) (inSet:d∈ds):visibleCase (leftModel 9 11 3 4 1 (shape d)) (rightModel 9 11 3 4 2 (shape d)):=by
  intro L R li ri lr rl
  have up:Raised d ⟨9,4,8,3⟩:=(by decide +kernel : ∀d∈ds,Raised d ⟨9,4,8,3⟩) _ inSet
  apply visiblePrices li ri W freeWeight lr rl
  · exact lowerVisible (c:=⟨9,4,8,3⟩) up passW
  · exact zeroWeight _
  · exact (by decide +kernel : ∀e∈ds,W.limit (leftModel 9 11 3 4 1 (shape e))+freeWeight.limit (rightModel 9 11 3 4 2 (shape e))<0) _ inSet
end Cached8101.Cross.BlockBudget.Front21.P22PureCone1
#print axioms Cached8101.Cross.BlockBudget.Front21.P22PureCone1.sound
