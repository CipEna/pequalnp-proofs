import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D11X1X3X1L8
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D11X1X3X1Base
abbrev capW:Meter:=⟨2,11⟩
def WScore (a:Atom):Int:=(-54516:Int)*probe4 a+((9570:Int)*mixedUseFn a+((1584:Int)*mixedFringeFn a+(0)))
theorem sumW (L:Ledger):L.total WScore=(-54516:Int)*L.total probe4+((9570:Int)*L.total mixedUseFn+((1584:Int)*L.total mixedFringeFn+(0))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![218832,70518,0,0,104502],![55096,18624,23280,11640,0,0,2328,2328,19012,37444,0,0,4656,4656,0,15672,0],825⟩
def priceW (a:Atom):Int:=(![218832,70518,0,0,104502] : Fin 5→Int) a.role - 55096*(a.n:Int) - 18624*(a.t:Int) - 23280*((if a.pure then a.h else 0):Int) - 11640*((if a.pure then a.v else 0):Int) - 2328*((a.h*a.mt):Int) - 2328*((a.h*a.mf):Int) + 19012*((en a.n a.h):Int) + 37444*((a.n*a.v):Int) + 4656*((if a.extra then a.mt else 0):Int) + 4656*((if a.extra then a.mf else 0):Int) - 15672*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 825*(a.owners:Int) - 5280*(a.visibleRoom l:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 5280 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 5280 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P23D11X1X3X1Data.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,11⟩
def ZScore (a:Atom):Int:=(1584:Int)*mixedUseFn a+((9570:Int)*mixedFringeFn a+(0))
theorem sumZ (L:Ledger):L.total ZScore=(1584:Int)*L.total mixedUseFn+((9570:Int)*L.total mixedFringeFn+(0)):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![49104,5280,0,0,14256],![7392,1584,0,5511,0,1584,1584,1584,2640,0,0,0,0,0,0,0,0],5280⟩
def priceZ (a:Atom):Int:=(![49104,5280,0,0,14256] : Fin 5→Int) a.role - 7392*(a.n:Int) - 1584*(a.t:Int) - 5511*((if a.pure then a.v else 0):Int) - 1584*((if a.pure then a.b else 0):Int) - 1584*((a.h*a.mt):Int) - 1584*((a.h*a.mf):Int) + 2640*((en a.n a.h):Int) + 5280*(a.owners:Int) - 825*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 825 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 825 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P23D11X1X3X1Data.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D11X1X3X1L8
