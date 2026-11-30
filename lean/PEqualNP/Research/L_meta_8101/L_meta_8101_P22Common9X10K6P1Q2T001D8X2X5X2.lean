import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Scan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22CoupledPrices
namespace Cached8101.Cross.BlockBudget.Front21.P22Common9X10K6P1Q2T001D8X2X5X2
set_option maxRecDepth 65000
set_option maxHeartbeats 250000000
abbrev l:Params:=⟨9,10,6,1,0,0,1,4,5,3,⟨8,2,5,2⟩⟩
abbrev r:Params:=⟨10,9,6,2,0,0,1,5,4,4,⟨8,5,2,2⟩⟩
def W:Weigh:=⟨![-12,0,0,0,0],![0,0,0,0,0,0,1,2,0,0,0,0,1,7,2,0,0],0⟩
def priceW (a:Atom):Int:=(![-12,0,0,0,0] : Fin 5→Int) a.role - 1*(a.qty 6:Int) - 2*(a.qty 7:Int) + 1*(a.qty 12:Int) + 7*(a.qty 13:Int) + 2*(a.qty 14:Int) + mixPrice 0 0 a
theorem costW (a:Atom):W.visibleBill 0 l a+1*mixPrice 0 0 a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passW:Charged l W 0 0 0:=by
  intro a loc pos;rw [costW];apply of_decide_eq_true
  exact scanAll (m:=l) (pay:=fun a=>decide (0≤priceW a)) (by decide +kernel) a loc pos
def Z:Weigh:=⟨![0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![0,0,0,0,0] : Fin 5→Int) a.role + mixPrice 0 0 a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*mixPrice 0 0 a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw] <;> ring
theorem passZ:Charged r Z 0 0 0:=by
  intro a _ _;rw [costZ];simp [priceZ,mixPrice];generalize a.role=j;fin_cases j <;> decide
def ds : List Caps := [⟨8,1,5,2⟩,⟨8,2,5,1⟩]
def shape (d:Caps):SignedRow:=(6,1,2,⟨0,0,1⟩,d)
theorem sound (D:Caps) (hm:D∈ds):coupledCase (leftModel 9 10 4 5 3 (shape D)) (rightModel 9 10 4 5 4 (shape D)):=by
  intro L R _ _ li ri lr rl _ _ oc pc
  have up:Raised D ⟨8,2,5,2⟩ ∧ Raised D.flip ⟨8,5,2,2⟩:=(by decide +kernel : ∀v∈ds,Raised v ⟨8,2,5,2⟩ ∧ Raised v.flip ⟨8,5,2,2⟩) _ hm
  apply coupledPrices li ri W Z 0 0 lr rl oc pc
  · exact lowerCharged (d:=⟨8,2,5,2⟩) up.1 passW
  · exact lowerCharged (d:=⟨8,5,2,2⟩) up.2 passZ
  · exact (by decide +kernel : ∀v∈ds,W.limit (leftModel 9 10 4 5 3 (shape v))+Z.limit (rightModel 9 10 4 5 4 (shape v))+((0:Int)+0)*(leftModel 9 10 4 5 3 (shape v)).mixedSigns<0) _ hm
end Cached8101.Cross.BlockBudget.Front21.P22Common9X10K6P1Q2T001D8X2X5X2
#print axioms Cached8101.Cross.BlockBudget.Front21.P22Common9X10K6P1Q2T001D8X2X5X2.sound
