import PEqualNP.Research.L_meta_8101.L_meta_8101_P22FastScan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22CoupledPrices
namespace Cached8101.Cross.BlockBudget.Front21.P22Common9X11K8P2Q2T011D11X2X2X2
set_option maxRecDepth 65000
set_option maxHeartbeats 250000000
abbrev l:Params:=⟨9,11,8,2,0,1,1,3,4,1,⟨11,2,2,2⟩⟩
abbrev r:Params:=⟨11,9,8,2,1,0,1,4,3,2,⟨11,2,2,2⟩⟩
def W:Weigh:=⟨![14904,2430,0,0,6156],![2268,1512,324,0,1296,0,324,0,1026,0,0,0,648,0,0,1296,0],27⟩
def priceW (a:Atom):Int:=(![14904,2430,0,0,6156] : Fin 5→Int) a.role - 2268*(a.n:Int) - 1512*(a.t:Int) - 324*((if a.pure then a.h else 0):Int) - 1296*((if a.pure then a.g else 0):Int) - 324*((a.h*a.mt):Int) + 1026*((en a.n a.h):Int) + 648*((if a.extra then a.mt else 0):Int) - 1296*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 27*(a.owners:Int) + mixPrice 0 1296 a
theorem costW (a:Atom):W.visibleBill 0 l a+1*mixPrice 0 1296 a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:Charged l W 0 0 1296:=by
  intro a loc pos;rw [costW];apply of_decide_eq_true
  exact scanRowsSound (m:=l) (pay:=fun a=>decide (0≤priceW a)) (by decide +kernel) a loc pos
def Z:Weigh:=⟨![26064,9264,15840,0,11616],![7488,1296,960,2760,432,432,528,528,2856,376,0,0,1056,1056,0,509,0],0⟩
def priceZ (a:Atom):Int:=(![26064,9264,15840,0,11616] : Fin 5→Int) a.role - 7488*(a.n:Int) - 1296*(a.t:Int) - 960*((if a.pure then a.h else 0):Int) - 2760*((if a.pure then a.v else 0):Int) - 432*((if a.pure then a.g else 0):Int) - 432*((if a.pure then a.b else 0):Int) - 528*((a.h*a.mt):Int) - 528*((a.h*a.mf):Int) + 2856*((en a.n a.h):Int) + 376*((a.n*a.v):Int) + 1056*((if a.extra then a.mt else 0):Int) + 1056*((if a.extra then a.mf else 0):Int) - 509*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) - 27*(a.visibleRoom r:Int) + mixPrice 1296 0 a
theorem costZ (a:Atom):Z.visibleBill 27 r a+1*mixPrice 1296 0 a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:Charged r Z 27 1296 0:=by
  intro a loc pos;rw [costZ];apply of_decide_eq_true
  exact scanRowsSound (m:=r) (pay:=fun a=>decide (0≤priceZ a)) (by decide +kernel) a loc pos
def ds : List Caps := [⟨11,1,2,2⟩,⟨11,2,2,1⟩]
def shape (d:Caps):SignedRow:=(8,2,2,⟨0,1,1⟩,d)
theorem sound (D:Caps) (hm:D∈ds):coupledCase (leftModel 9 11 3 4 1 (shape D)) (rightModel 9 11 3 4 2 (shape D)):=by
  intro L R _ _ li ri lr rl _ _ oc pc
  have up:Raised D ⟨11,2,2,2⟩ ∧ Raised D.flip ⟨11,2,2,2⟩:=(by decide +kernel : ∀v∈ds,Raised v ⟨11,2,2,2⟩ ∧ Raised v.flip ⟨11,2,2,2⟩) _ hm
  apply coupledPrices li ri W Z 0 1296 lr rl oc pc
  · exact lowerCharged (d:=⟨11,2,2,2⟩) up.1 passW
  · exact lowerCharged (d:=⟨11,2,2,2⟩) up.2 passZ
  · exact (by decide +kernel : ∀v∈ds,W.limit (leftModel 9 11 3 4 1 (shape v))+Z.limit (rightModel 9 11 3 4 2 (shape v))+((0:Int)+1296)*(leftModel 9 11 3 4 1 (shape v)).mixedSigns<0) _ hm
end Cached8101.Cross.BlockBudget.Front21.P22Common9X11K8P2Q2T011D11X2X2X2
#print axioms Cached8101.Cross.BlockBudget.Front21.P22Common9X11K8P2Q2T011D11X2X2X2.sound
