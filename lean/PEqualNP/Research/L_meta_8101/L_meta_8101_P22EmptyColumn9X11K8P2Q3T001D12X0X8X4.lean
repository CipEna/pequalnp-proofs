import PEqualNP.Research.L_meta_8101.L_meta_8101_P22FastScan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22CoupledPrices
namespace Cached8101.Cross.BlockBudget.Front21.P22EmptyColumn9X11K8P2Q3T001D12X0X8X4
set_option maxRecDepth 65000
set_option maxHeartbeats 250000000
abbrev l:Params:=⟨9,11,8,2,0,0,1,3,4,1,⟨12,0,8,4⟩⟩
abbrev r:Params:=⟨11,9,8,3,0,0,1,4,3,2,⟨12,8,0,4⟩⟩
def W:Weigh:=⟨![133161,0,0,0,41468],![6384,684,6844,5464,855,0,5924,0,0,0,0,0,18980,0,0,342,0],6384⟩
def priceW (a:Atom):Int:=(![133161,0,0,0,41468] : Fin 5→Int) a.role - 6384*(a.n:Int) - 684*(a.t:Int) - 6844*((if a.pure then a.h else 0):Int) - 5464*((if a.pure then a.v else 0):Int) - 855*((if a.pure then a.g else 0):Int) - 5924*((a.h*a.mt):Int) + 18980*((if a.extra then a.mt else 0):Int) - 342*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 6384*(a.owners:Int) + mixPrice 4788 342 a
theorem costW (a:Atom):W.visibleBill 0 l a+1*mixPrice 4788 342 a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:Charged l W 0 4788 342:=by
  intro a loc pos;rw [costW];apply of_decide_eq_true
  exact scanRowsSound (m:=l) (pay:=fun a=>decide (0≤priceW a)) (by decide +kernel) a loc pos
def Z:Weigh:=⟨![517104,19152,0,0,207746],![14364,120612,13984,0,0,0,27626,798,7182,2394,51376,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![517104,19152,0,0,207746] : Fin 5→Int) a.role - 14364*(a.n:Int) - 120612*(a.t:Int) - 13984*((if a.pure then a.h else 0):Int) - 27626*((a.h*a.mt):Int) - 798*((a.h*a.mf):Int) + 7182*((en a.n a.h):Int) + 2394*((a.n*a.v):Int) + 51376*((ce a.t a.g):Int) - 6384*(a.visibleRoom r:Int) + mixPrice 342 4788 a
theorem costZ (a:Atom):Z.visibleBill 6384 r a+1*mixPrice 342 4788 a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:Charged r Z 6384 342 4788:=by
  intro a loc pos;rw [costZ];apply of_decide_eq_true
  exact scanRowsSound (m:=r) (pay:=fun a=>decide (0≤priceZ a)) (by decide +kernel) a loc pos
def ds : List Caps := [⟨11,0,4,1⟩,⟨10,0,5,1⟩,⟨9,0,6,1⟩,⟨8,0,7,1⟩,⟨7,0,8,1⟩,⟨11,0,3,2⟩,⟨10,0,4,2⟩,⟨9,0,5,2⟩,⟨8,0,6,2⟩,⟨7,0,7,2⟩,⟨11,0,2,3⟩,⟨10,0,3,3⟩,⟨9,0,4,3⟩,⟨8,0,5,3⟩,⟨7,0,6,3⟩,⟨12,0,0,4⟩,⟨11,0,1,4⟩,⟨10,0,2,4⟩,⟨9,0,3,4⟩,⟨8,0,4,4⟩,⟨7,0,5,4⟩]
def shape (d:Caps):SignedRow:=(8,2,3,⟨0,0,1⟩,d)
theorem sound (D:Caps) (hm:D∈ds):coupledCase (leftModel 9 11 3 4 1 (shape D)) (rightModel 9 11 3 4 2 (shape D)):=by
  intro L R _ _ li ri lr rl _ _ oc pc
  have up:Raised D ⟨12,0,8,4⟩ ∧ Raised D.flip ⟨12,8,0,4⟩:=(by decide +kernel : ∀v∈ds,Raised v ⟨12,0,8,4⟩ ∧ Raised v.flip ⟨12,8,0,4⟩) _ hm
  apply coupledPrices li ri W Z 4788 342 lr rl oc pc
  · exact lowerCharged (d:=⟨12,0,8,4⟩) up.1 passW
  · exact lowerCharged (d:=⟨12,8,0,4⟩) up.2 passZ
  · exact (by decide +kernel : ∀v∈ds,W.limit (leftModel 9 11 3 4 1 (shape v))+Z.limit (rightModel 9 11 3 4 2 (shape v))+((4788:Int)+342)*(leftModel 9 11 3 4 1 (shape v)).mixedSigns<0) _ hm
end Cached8101.Cross.BlockBudget.Front21.P22EmptyColumn9X11K8P2Q3T001D12X0X8X4
#print axioms Cached8101.Cross.BlockBudget.Front21.P22EmptyColumn9X11K8P2Q3T001D12X0X8X4.sound
