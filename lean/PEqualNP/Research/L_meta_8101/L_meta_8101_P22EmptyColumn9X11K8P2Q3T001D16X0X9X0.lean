import PEqualNP.Research.L_meta_8101.L_meta_8101_P22FastScan
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22CoupledPrices
namespace Cached8101.Cross.BlockBudget.Front21.P22EmptyColumn9X11K8P2Q3T001D16X0X9X0
set_option maxRecDepth 65000
set_option maxHeartbeats 250000000
abbrev l:Params:=⟨9,11,8,2,0,0,1,3,4,1,⟨16,0,9,0⟩⟩
abbrev r:Params:=⟨11,9,8,3,0,0,1,4,3,2,⟨16,9,0,0⟩⟩
def W:Weigh:=⟨![58800,0,0,0,16464],![3528,488,2219,12292,0,0,2352,1997,196,0,0,0,6468,0,0,0,588],3528⟩
def priceW (a:Atom):Int:=(![58800,0,0,0,16464] : Fin 5→Int) a.role - 3528*(a.n:Int) - 488*(a.t:Int) - 2219*((if a.pure then a.h else 0):Int) - 12292*((if a.pure then a.v else 0):Int) - 2352*((a.h*a.mt):Int) - 1997*((a.h*a.mf):Int) + 196*((en a.n a.h):Int) + 6468*((if a.extra then a.mt else 0):Int) + 588*((tailCost a):Int) + 3528*(a.owners:Int) + mixPrice 3416 0 a
theorem costW (a:Atom):W.visibleBill 0 l a+1*mixPrice 3416 0 a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:Charged l W 0 3416 0:=by
  intro a loc pos;rw [costW];apply of_decide_eq_true
  exact scanRowsSound (m:=l) (pay:=fun a=>decide (0≤priceW a)) (by decide +kernel) a loc pos
def Z:Weigh:=⟨![68040,0,0,0,22456],![0,13020,0,7504,0,0,2184,2324,0,0,4116,56,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![68040,0,0,0,22456] : Fin 5→Int) a.role - 13020*(a.t:Int) - 7504*((if a.pure then a.v else 0):Int) - 2184*((a.h*a.mt):Int) - 2324*((a.h*a.mf):Int) + 4116*((ce a.t a.g):Int) + 56*((a.t*a.b):Int) - 3528*(a.visibleRoom r:Int) + mixPrice 0 3416 a
theorem costZ (a:Atom):Z.visibleBill 3528 r a+1*mixPrice 0 3416 a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:Charged r Z 3528 0 3416:=by
  intro a loc pos;rw [costZ];apply of_decide_eq_true
  exact scanRowsSound (m:=r) (pay:=fun a=>decide (0≤priceZ a)) (by decide +kernel) a loc pos
def ds : List Caps := [⟨16,0,0,0⟩,⟨15,0,1,0⟩,⟨14,0,2,0⟩,⟨13,0,3,0⟩,⟨12,0,4,0⟩,⟨11,0,5,0⟩,⟨10,0,6,0⟩,⟨9,0,7,0⟩,⟨8,0,8,0⟩,⟨7,0,9,0⟩]
def shape (d:Caps):SignedRow:=(8,2,3,⟨0,0,1⟩,d)
theorem sound (D:Caps) (hm:D∈ds):coupledCase (leftModel 9 11 3 4 1 (shape D)) (rightModel 9 11 3 4 2 (shape D)):=by
  intro L R _ _ li ri lr rl _ _ oc pc
  have up:Raised D ⟨16,0,9,0⟩ ∧ Raised D.flip ⟨16,9,0,0⟩:=(by decide +kernel : ∀v∈ds,Raised v ⟨16,0,9,0⟩ ∧ Raised v.flip ⟨16,9,0,0⟩) _ hm
  apply coupledPrices li ri W Z 3416 0 lr rl oc pc
  · exact lowerCharged (d:=⟨16,0,9,0⟩) up.1 passW
  · exact lowerCharged (d:=⟨16,9,0,0⟩) up.2 passZ
  · exact (by decide +kernel : ∀v∈ds,W.limit (leftModel 9 11 3 4 1 (shape v))+Z.limit (rightModel 9 11 3 4 2 (shape v))+((3416:Int)+0)*(leftModel 9 11 3 4 1 (shape v)).mixedSigns<0) _ hm
end Cached8101.Cross.BlockBudget.Front21.P22EmptyColumn9X11K8P2Q3T001D16X0X9X0
#print axioms Cached8101.Cross.BlockBudget.Front21.P22EmptyColumn9X11K8P2Q3T001D16X0X9X0.sound
