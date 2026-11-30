import PEqualNP.Research.L_meta_8101.L_meta_8101_P22FastScan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22CoupledPrices
namespace Cached8101.Cross.BlockBudget.Front21.P22EmptyColumn9X11K8P2Q3T001D14X0X2X3
set_option maxRecDepth 65000
set_option maxHeartbeats 250000000
abbrev l:Params:=⟨9,11,8,2,0,0,1,3,4,1,⟨14,0,2,3⟩⟩
abbrev r:Params:=⟨11,9,8,3,0,0,1,4,3,2,⟨14,2,0,3⟩⟩
def W:Weigh:=⟨![37173,474,0,0,8415],![1464,2770,1227,516,2454,0,990,0,237,0,0,0,2733,0,0,2196,0],990⟩
def priceW (a:Atom):Int:=(![37173,474,0,0,8415] : Fin 5→Int) a.role - 1464*(a.n:Int) - 2770*(a.t:Int) - 1227*((if a.pure then a.h else 0):Int) - 516*((if a.pure then a.v else 0):Int) - 2454*((if a.pure then a.g else 0):Int) - 990*((a.h*a.mt):Int) + 237*((en a.n a.h):Int) + 2733*((if a.extra then a.mt else 0):Int) - 2196*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 990*(a.owners:Int) - 495*(a.visibleRoom l:Int) + mixPrice 5835 1206 a
theorem costW (a:Atom):W.visibleBill 495 l a+1*mixPrice 5835 1206 a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:Charged l W 495 5835 1206:=by
  intro a loc pos;rw [costW];apply of_decide_eq_true
  exact scanRowsSound (m:=l) (pay:=fun a=>decide (0≤priceW a)) (by decide +kernel) a loc pos
def Z:Weigh:=⟨![26730,285,0,0,9142],![780,5967,716,0,0,0,1306,225,240,0,2639,0,0,385,0,0,0],495⟩
def priceZ (a:Atom):Int:=(![26730,285,0,0,9142] : Fin 5→Int) a.role - 780*(a.n:Int) - 5967*(a.t:Int) - 716*((if a.pure then a.h else 0):Int) - 1306*((a.h*a.mt):Int) - 225*((a.h*a.mf):Int) + 240*((en a.n a.h):Int) + 2639*((ce a.t a.g):Int) + 385*((if a.extra then a.mf else 0):Int) + 495*(a.owners:Int) - 990*(a.visibleRoom r:Int) + mixPrice 1206 5835 a
theorem costZ (a:Atom):Z.visibleBill 990 r a+1*mixPrice 1206 5835 a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:Charged r Z 990 1206 5835:=by
  intro a loc pos;rw [costZ];apply of_decide_eq_true
  exact scanRowsSound (m:=r) (pay:=fun a=>decide (0≤priceZ a)) (by decide +kernel) a loc pos
def ds : List Caps := [⟨14,0,0,2⟩,⟨13,0,1,2⟩,⟨12,0,2,2⟩,⟨13,0,0,3⟩,⟨12,0,1,3⟩]
def shape (d:Caps):SignedRow:=(8,2,3,⟨0,0,1⟩,d)
theorem sound (D:Caps) (hm:D∈ds):coupledCase (leftModel 9 11 3 4 1 (shape D)) (rightModel 9 11 3 4 2 (shape D)):=by
  intro L R _ _ li ri lr rl _ _ oc pc
  have up:Raised D ⟨14,0,2,3⟩ ∧ Raised D.flip ⟨14,2,0,3⟩:=(by decide +kernel : ∀v∈ds,Raised v ⟨14,0,2,3⟩ ∧ Raised v.flip ⟨14,2,0,3⟩) _ hm
  apply coupledPrices li ri W Z 5835 1206 lr rl oc pc
  · exact lowerCharged (d:=⟨14,0,2,3⟩) up.1 passW
  · exact lowerCharged (d:=⟨14,2,0,3⟩) up.2 passZ
  · exact (by decide +kernel : ∀v∈ds,W.limit (leftModel 9 11 3 4 1 (shape v))+Z.limit (rightModel 9 11 3 4 2 (shape v))+((5835:Int)+1206)*(leftModel 9 11 3 4 1 (shape v)).mixedSigns<0) _ hm
end Cached8101.Cross.BlockBudget.Front21.P22EmptyColumn9X11K8P2Q3T001D14X0X2X3
#print axioms Cached8101.Cross.BlockBudget.Front21.P22EmptyColumn9X11K8P2Q3T001D14X0X2X3.sound
