import PEqualNP.Research.L_meta_8101.L_meta_8101_P22FastScan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22CoupledPrices
namespace Cached8101.Cross.BlockBudget.Front21.P22Common9X11K8P2Q2T011D12X1X3X0
set_option maxRecDepth 65000
set_option maxHeartbeats 250000000
abbrev l:Params:=⟨9,11,8,2,0,1,1,3,4,1,⟨12,1,3,0⟩⟩
abbrev r:Params:=⟨11,9,8,2,1,0,1,4,3,2,⟨12,3,1,0⟩⟩
def W:Weigh:=⟨![4830,168,0,0,2016],![336,364,112,1400,126,0,140,140,84,0,0,0,336,0,0,0,84],168⟩
def priceW (a:Atom):Int:=(![4830,168,0,0,2016] : Fin 5→Int) a.role - 336*(a.n:Int) - 364*(a.t:Int) - 112*((if a.pure then a.h else 0):Int) - 1400*((if a.pure then a.v else 0):Int) - 126*((if a.pure then a.g else 0):Int) - 140*((a.h*a.mt):Int) - 140*((a.h*a.mf):Int) + 84*((en a.n a.h):Int) + 336*((if a.extra then a.mt else 0):Int) + 84*((tailCost a):Int) + 168*(a.owners:Int) + mixPrice 0 0 a
theorem costW (a:Atom):W.visibleBill 0 l a+1*mixPrice 0 0 a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:Charged l W 0 0 0:=by
  intro a loc pos;rw [costW];apply of_decide_eq_true
  exact scanRowsSound (m:=l) (pay:=fun a=>decide (0≤priceW a)) (by decide +kernel) a loc pos
def Z:Weigh:=⟨![6750,1386,4644,0,3078],![837,594,297,912,0,0,135,135,279,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![6750,1386,4644,0,3078] : Fin 5→Int) a.role - 837*(a.n:Int) - 594*(a.t:Int) - 297*((if a.pure then a.h else 0):Int) - 912*((if a.pure then a.v else 0):Int) - 135*((a.h*a.mt):Int) - 135*((a.h*a.mf):Int) + 279*((en a.n a.h):Int) - 168*(a.visibleRoom r:Int) + mixPrice 0 0 a
theorem costZ (a:Atom):Z.visibleBill 168 r a+1*mixPrice 0 0 a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:Charged r Z 168 0 0:=by
  intro a loc pos;rw [costZ];apply of_decide_eq_true
  exact scanRowsSound (m:=r) (pay:=fun a=>decide (0≤priceZ a)) (by decide +kernel) a loc pos
def ds : List Caps := [⟨12,1,3,0⟩]
def shape (d:Caps):SignedRow:=(8,2,2,⟨0,1,1⟩,d)
theorem sound (D:Caps) (hm:D∈ds):coupledCase (leftModel 9 11 3 4 1 (shape D)) (rightModel 9 11 3 4 2 (shape D)):=by
  intro L R _ _ li ri lr rl _ _ oc pc
  have up:Raised D ⟨12,1,3,0⟩ ∧ Raised D.flip ⟨12,3,1,0⟩:=(by decide +kernel : ∀v∈ds,Raised v ⟨12,1,3,0⟩ ∧ Raised v.flip ⟨12,3,1,0⟩) _ hm
  apply coupledPrices li ri W Z 0 0 lr rl oc pc
  · exact lowerCharged (d:=⟨12,1,3,0⟩) up.1 passW
  · exact lowerCharged (d:=⟨12,3,1,0⟩) up.2 passZ
  · exact (by decide +kernel : ∀v∈ds,W.limit (leftModel 9 11 3 4 1 (shape v))+Z.limit (rightModel 9 11 3 4 2 (shape v))+((0:Int)+0)*(leftModel 9 11 3 4 1 (shape v)).mixedSigns<0) _ hm
end Cached8101.Cross.BlockBudget.Front21.P22Common9X11K8P2Q2T011D12X1X3X0
#print axioms Cached8101.Cross.BlockBudget.Front21.P22Common9X11K8P2Q2T011D12X1X3X0.sound
