import PEqualNP.Research.L_meta_8101.L_meta_8101_P22FastScan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22CoupledPrices
namespace Cached8101.Cross.BlockBudget.Front21.P22EmptyColumn9X11K8P2Q3T010D16X0X9X4
set_option maxRecDepth 65000
set_option maxHeartbeats 250000000
abbrev l:Params:=⟨9,11,8,2,0,1,0,3,4,1,⟨16,0,9,4⟩⟩
abbrev r:Params:=⟨11,9,8,3,1,0,0,4,3,2,⟨16,9,0,4⟩⟩
def W:Weigh:=⟨![156,36,0,0,0],![28,17,0,5,6,12,4,1,10,0,0,0,8,2,0,0,0],0⟩
def priceW (a:Atom):Int:=(![156,36,0,0,0] : Fin 5→Int) a.role - 28*(a.n:Int) - 17*(a.t:Int) - 5*((if a.pure then a.v else 0):Int) - 6*((if a.pure then a.g else 0):Int) - 12*((if a.pure then a.b else 0):Int) - 4*((a.h*a.mt):Int) - 1*((a.h*a.mf):Int) + 10*((en a.n a.h):Int) + 8*((if a.extra then a.mt else 0):Int) + 2*((if a.extra then a.mf else 0):Int) + mixPrice 0 0 a
theorem costW (a:Atom):W.visibleBill 0 l a+1*mixPrice 0 0 a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:Charged l W 0 0 0:=by
  intro a loc pos;rw [costW];apply of_decide_eq_true
  exact scanRowsSound (m:=l) (pay:=fun a=>decide (0≤priceW a)) (by decide +kernel) a loc pos
def Z:Weigh:=⟨![0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![0,0,0,0,0] : Fin 5→Int) a.role + mixPrice 0 0 a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*mixPrice 0 0 a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:Charged r Z 0 0 0:=by
  intro a _ _;rw [costZ];simp [priceZ,mixPrice];generalize a.role=j;fin_cases j <;> decide
def ds : List Caps := [⟨16,0,0,0⟩,⟨15,0,1,0⟩,⟨14,0,2,0⟩,⟨13,0,3,0⟩,⟨12,0,4,0⟩,⟨11,0,5,0⟩,⟨10,0,6,0⟩,⟨9,0,7,0⟩,⟨8,0,8,0⟩,⟨7,0,9,0⟩,⟨15,0,0,1⟩,⟨14,0,1,1⟩,⟨13,0,2,1⟩,⟨12,0,3,1⟩,⟨11,0,4,1⟩,⟨10,0,5,1⟩,⟨9,0,6,1⟩,⟨8,0,7,1⟩,⟨7,0,8,1⟩,⟨14,0,0,2⟩,⟨13,0,1,2⟩,⟨12,0,2,2⟩,⟨11,0,3,2⟩,⟨10,0,4,2⟩,⟨9,0,5,2⟩,⟨8,0,6,2⟩,⟨7,0,7,2⟩,⟨13,0,0,3⟩,⟨12,0,1,3⟩,⟨11,0,2,3⟩,⟨10,0,3,3⟩,⟨9,0,4,3⟩,⟨8,0,5,3⟩,⟨7,0,6,3⟩,⟨12,0,0,4⟩,⟨11,0,1,4⟩,⟨10,0,2,4⟩,⟨9,0,3,4⟩,⟨8,0,4,4⟩,⟨7,0,5,4⟩]
def shape (d:Caps):SignedRow:=(8,2,3,⟨0,1,0⟩,d)
theorem sound (D:Caps) (hm:D∈ds):coupledCase (leftModel 9 11 3 4 1 (shape D)) (rightModel 9 11 3 4 2 (shape D)):=by
  intro L R _ _ li ri lr rl _ _ oc pc
  have up:Raised D ⟨16,0,9,4⟩ ∧ Raised D.flip ⟨16,9,0,4⟩:=(by decide +kernel : ∀v∈ds,Raised v ⟨16,0,9,4⟩ ∧ Raised v.flip ⟨16,9,0,4⟩) _ hm
  apply coupledPrices li ri W Z 0 0 lr rl oc pc
  · exact lowerCharged (d:=⟨16,0,9,4⟩) up.1 passW
  · exact lowerCharged (d:=⟨16,9,0,4⟩) up.2 passZ
  · exact (by decide +kernel : ∀v∈ds,W.limit (leftModel 9 11 3 4 1 (shape v))+Z.limit (rightModel 9 11 3 4 2 (shape v))+((0:Int)+0)*(leftModel 9 11 3 4 1 (shape v)).mixedSigns<0) _ hm
end Cached8101.Cross.BlockBudget.Front21.P22EmptyColumn9X11K8P2Q3T010D16X0X9X4
#print axioms Cached8101.Cross.BlockBudget.Front21.P22EmptyColumn9X11K8P2Q3T010D16X0X9X4.sound
