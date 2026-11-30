import PEqualNP.Research.L_meta_8101.L_meta_8101_P22FastScan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22CoupledPrices
namespace Cached8101.Cross.BlockBudget.Front21.P22EmptyColumn9X11K8P2Q3T001D12X0X3X1
set_option maxRecDepth 65000
set_option maxHeartbeats 250000000
abbrev l:Params:=⟨9,11,8,2,0,0,1,3,4,1,⟨12,0,3,1⟩⟩
abbrev r:Params:=⟨11,9,8,3,0,0,1,4,3,2,⟨12,3,0,1⟩⟩
def W:Weigh:=⟨![50715924,1934975,0,0,9287880],![3980520,2794795,1492695,5804925,3053513,0,1326840,1160985,1105700,0,0,0,2598395,2100830,0,1122866,1382125],2045545⟩
def priceW (a:Atom):Int:=(![50715924,1934975,0,0,9287880] : Fin 5→Int) a.role - 3980520*(a.n:Int) - 2794795*(a.t:Int) - 1492695*((if a.pure then a.h else 0):Int) - 5804925*((if a.pure then a.v else 0):Int) - 3053513*((if a.pure then a.g else 0):Int) - 1326840*((a.h*a.mt):Int) - 1160985*((a.h*a.mf):Int) + 1105700*((en a.n a.h):Int) + 2598395*((if a.extra then a.mt else 0):Int) + 2100830*((if a.extra then a.mf else 0):Int) - 1122866*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 1382125*((tailCost a):Int) + 2045545*(a.owners:Int) - 588805*(a.visibleRoom l:Int) + mixPrice 8384385 2292361 a
theorem costW (a:Atom):W.visibleBill 588805 l a+1*mixPrice 8384385 2292361 a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:Charged l W 588805 8384385 2292361:=by
  intro a loc pos;rw [costW];apply of_decide_eq_true
  exact scanRowsSound (m:=l) (pay:=fun a=>decide (0≤priceW a)) (by decide +kernel) a loc pos
def Z:Weigh:=⟨![38153160,1513072,0,0,12359235],![1134804,8429704,0,77735,0,1177880,1765605,777939,567402,283701,3436913,0,0,0,0,0,0],588805⟩
def priceZ (a:Atom):Int:=(![38153160,1513072,0,0,12359235] : Fin 5→Int) a.role - 1134804*(a.n:Int) - 8429704*(a.t:Int) - 77735*((if a.pure then a.v else 0):Int) - 1177880*((if a.pure then a.b else 0):Int) - 1765605*((a.h*a.mt):Int) - 777939*((a.h*a.mf):Int) + 567402*((en a.n a.h):Int) + 283701*((a.n*a.v):Int) + 3436913*((ce a.t a.g):Int) + 588805*(a.owners:Int) - 2045545*(a.visibleRoom r:Int) + mixPrice 2292361 8384385 a
theorem costZ (a:Atom):Z.visibleBill 2045545 r a+1*mixPrice 2292361 8384385 a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:Charged r Z 2045545 2292361 8384385:=by
  intro a loc pos;rw [costZ];apply of_decide_eq_true
  exact scanRowsSound (m:=r) (pay:=fun a=>decide (0≤priceZ a)) (by decide +kernel) a loc pos
def ds : List Caps := [⟨12,0,3,1⟩]
def shape (d:Caps):SignedRow:=(8,2,3,⟨0,0,1⟩,d)
theorem sound (D:Caps) (hm:D∈ds):coupledCase (leftModel 9 11 3 4 1 (shape D)) (rightModel 9 11 3 4 2 (shape D)):=by
  intro L R _ _ li ri lr rl _ _ oc pc
  have up:Raised D ⟨12,0,3,1⟩ ∧ Raised D.flip ⟨12,3,0,1⟩:=(by decide +kernel : ∀v∈ds,Raised v ⟨12,0,3,1⟩ ∧ Raised v.flip ⟨12,3,0,1⟩) _ hm
  apply coupledPrices li ri W Z 8384385 2292361 lr rl oc pc
  · exact lowerCharged (d:=⟨12,0,3,1⟩) up.1 passW
  · exact lowerCharged (d:=⟨12,3,0,1⟩) up.2 passZ
  · exact (by decide +kernel : ∀v∈ds,W.limit (leftModel 9 11 3 4 1 (shape v))+Z.limit (rightModel 9 11 3 4 2 (shape v))+((8384385:Int)+2292361)*(leftModel 9 11 3 4 1 (shape v)).mixedSigns<0) _ hm
end Cached8101.Cross.BlockBudget.Front21.P22EmptyColumn9X11K8P2Q3T001D12X0X3X1
#print axioms Cached8101.Cross.BlockBudget.Front21.P22EmptyColumn9X11K8P2Q3T001D12X0X3X1.sound
