import PEqualNP.Research.L_meta_8101.L_meta_8101_P22FastScan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22CoupledPrices
namespace Cached8101.Cross.BlockBudget.Front21.P22Common9X11K8P2Q2T011D12X1X2X1
set_option maxRecDepth 65000
set_option maxHeartbeats 250000000
abbrev l:Params:=⟨9,11,8,2,0,1,1,3,4,1,⟨12,1,2,1⟩⟩
abbrev r:Params:=⟨11,9,8,2,1,0,1,4,3,2,⟨12,2,1,1⟩⟩
def W:Weigh:=⟨![87120,2420,0,0,25410],![7260,2420,3630,0,2420,0,3630,0,2420,0,0,0,6050,0,0,671,0],4840⟩
def priceW (a:Atom):Int:=(![87120,2420,0,0,25410] : Fin 5→Int) a.role - 7260*(a.n:Int) - 2420*(a.t:Int) - 3630*((if a.pure then a.h else 0):Int) - 2420*((if a.pure then a.g else 0):Int) - 3630*((a.h*a.mt):Int) + 2420*((en a.n a.h):Int) + 6050*((if a.extra then a.mt else 0):Int) - 671*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 4840*(a.owners:Int) - 1749*(a.visibleRoom l:Int) + mixPrice 0 19910 a
theorem costW (a:Atom):W.visibleBill 1749 l a+1*mixPrice 0 19910 a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:Charged l W 1749 0 19910:=by
  intro a loc pos;rw [costW];apply of_decide_eq_true
  exact scanRowsSound (m:=l) (pay:=fun a=>decide (0≤priceW a)) (by decide +kernel) a loc pos
def Z:Weigh:=⟨![522360,150462,322500,0,193500],![82190,37470,21880,64430,8780,0,10750,10750,26710,2060,4390,0,0,0,0,0,0],1749⟩
def priceZ (a:Atom):Int:=(![522360,150462,322500,0,193500] : Fin 5→Int) a.role - 82190*(a.n:Int) - 37470*(a.t:Int) - 21880*((if a.pure then a.h else 0):Int) - 64430*((if a.pure then a.v else 0):Int) - 8780*((if a.pure then a.g else 0):Int) - 10750*((a.h*a.mt):Int) - 10750*((a.h*a.mf):Int) + 26710*((en a.n a.h):Int) + 2060*((a.n*a.v):Int) + 4390*((ce a.t a.g):Int) + 1749*(a.owners:Int) - 4840*(a.visibleRoom r:Int) + mixPrice 19910 0 a
theorem costZ (a:Atom):Z.visibleBill 4840 r a+1*mixPrice 19910 0 a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:Charged r Z 4840 19910 0:=by
  intro a loc pos;rw [costZ];apply of_decide_eq_true
  exact scanRowsSound (m:=r) (pay:=fun a=>decide (0≤priceZ a)) (by decide +kernel) a loc pos
def ds : List Caps := [⟨12,1,2,1⟩]
def shape (d:Caps):SignedRow:=(8,2,2,⟨0,1,1⟩,d)
theorem sound (D:Caps) (hm:D∈ds):coupledCase (leftModel 9 11 3 4 1 (shape D)) (rightModel 9 11 3 4 2 (shape D)):=by
  intro L R _ _ li ri lr rl _ _ oc pc
  have up:Raised D ⟨12,1,2,1⟩ ∧ Raised D.flip ⟨12,2,1,1⟩:=(by decide +kernel : ∀v∈ds,Raised v ⟨12,1,2,1⟩ ∧ Raised v.flip ⟨12,2,1,1⟩) _ hm
  apply coupledPrices li ri W Z 0 19910 lr rl oc pc
  · exact lowerCharged (d:=⟨12,1,2,1⟩) up.1 passW
  · exact lowerCharged (d:=⟨12,2,1,1⟩) up.2 passZ
  · exact (by decide +kernel : ∀v∈ds,W.limit (leftModel 9 11 3 4 1 (shape v))+Z.limit (rightModel 9 11 3 4 2 (shape v))+((0:Int)+19910)*(leftModel 9 11 3 4 1 (shape v)).mixedSigns<0) _ hm
end Cached8101.Cross.BlockBudget.Front21.P22Common9X11K8P2Q2T011D12X1X2X1
#print axioms Cached8101.Cross.BlockBudget.Front21.P22Common9X11K8P2Q2T011D12X1X2X1.sound
