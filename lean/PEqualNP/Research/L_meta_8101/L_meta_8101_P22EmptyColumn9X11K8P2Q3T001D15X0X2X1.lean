import PEqualNP.Research.L_meta_8101.L_meta_8101_P22FastScan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22CoupledPrices
namespace Cached8101.Cross.BlockBudget.Front21.P22EmptyColumn9X11K8P2Q3T001D15X0X2X1
set_option maxRecDepth 65000
set_option maxHeartbeats 250000000
abbrev l:Params:=⟨9,11,8,2,0,0,1,3,4,1,⟨15,0,2,1⟩⟩
abbrev r:Params:=⟨11,9,8,3,0,0,1,4,3,2,⟨15,2,0,1⟩⟩
def W:Weigh:=⟨![4182,0,0,0,1027],![132,235,132,132,235,0,132,0,0,0,0,0,396,0,0,151,0],132⟩
def priceW (a:Atom):Int:=(![4182,0,0,0,1027] : Fin 5→Int) a.role - 132*(a.n:Int) - 235*(a.t:Int) - 132*((if a.pure then a.h else 0):Int) - 132*((if a.pure then a.v else 0):Int) - 235*((if a.pure then a.g else 0):Int) - 132*((a.h*a.mt):Int) + 396*((if a.extra then a.mt else 0):Int) - 151*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 132*(a.owners:Int) - 84*(a.visibleRoom l:Int) + mixPrice 470 312 a
theorem costW (a:Atom):W.visibleBill 84 l a+1*mixPrice 470 312 a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:Charged l W 84 470 312:=by
  intro a loc pos;rw [costW];apply of_decide_eq_true
  exact scanRowsSound (m:=l) (pay:=fun a=>decide (0≤priceW a)) (by decide +kernel) a loc pos
def Z:Weigh:=⟨![2874,0,0,0,672],![0,566,0,184,0,130,96,84,0,0,170,0,0,0,0,0,0],84⟩
def priceZ (a:Atom):Int:=(![2874,0,0,0,672] : Fin 5→Int) a.role - 566*(a.t:Int) - 184*((if a.pure then a.v else 0):Int) - 130*((if a.pure then a.b else 0):Int) - 96*((a.h*a.mt):Int) - 84*((a.h*a.mf):Int) + 170*((ce a.t a.g):Int) + 84*(a.owners:Int) - 132*(a.visibleRoom r:Int) + mixPrice 312 470 a
theorem costZ (a:Atom):Z.visibleBill 132 r a+1*mixPrice 312 470 a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:Charged r Z 132 312 470:=by
  intro a loc pos;rw [costZ];apply of_decide_eq_true
  exact scanRowsSound (m:=r) (pay:=fun a=>decide (0≤priceZ a)) (by decide +kernel) a loc pos
def ds : List Caps := [⟨15,0,0,1⟩,⟨14,0,1,1⟩,⟨13,0,2,1⟩]
def shape (d:Caps):SignedRow:=(8,2,3,⟨0,0,1⟩,d)
theorem sound (D:Caps) (hm:D∈ds):coupledCase (leftModel 9 11 3 4 1 (shape D)) (rightModel 9 11 3 4 2 (shape D)):=by
  intro L R _ _ li ri lr rl _ _ oc pc
  have up:Raised D ⟨15,0,2,1⟩ ∧ Raised D.flip ⟨15,2,0,1⟩:=(by decide +kernel : ∀v∈ds,Raised v ⟨15,0,2,1⟩ ∧ Raised v.flip ⟨15,2,0,1⟩) _ hm
  apply coupledPrices li ri W Z 470 312 lr rl oc pc
  · exact lowerCharged (d:=⟨15,0,2,1⟩) up.1 passW
  · exact lowerCharged (d:=⟨15,2,0,1⟩) up.2 passZ
  · exact (by decide +kernel : ∀v∈ds,W.limit (leftModel 9 11 3 4 1 (shape v))+Z.limit (rightModel 9 11 3 4 2 (shape v))+((470:Int)+312)*(leftModel 9 11 3 4 1 (shape v)).mixedSigns<0) _ hm
end Cached8101.Cross.BlockBudget.Front21.P22EmptyColumn9X11K8P2Q3T001D15X0X2X1
#print axioms Cached8101.Cross.BlockBudget.Front21.P22EmptyColumn9X11K8P2Q3T001D15X0X2X1.sound
