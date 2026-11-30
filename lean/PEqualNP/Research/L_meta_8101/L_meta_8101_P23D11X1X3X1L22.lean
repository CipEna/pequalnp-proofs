import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D11X1X3X1L22
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D11X1X3X1Base
abbrev capW:Meter:=⟨3,11⟩
def WScore (a:Atom):Int:=(-58:Int)*probe10 a+((-10856:Int)*probe11 a+((9963:Int)*mixedFringeFn a+(0)))
theorem sumW (L:Ledger):L.total WScore=(-58:Int)*L.total probe10+((-10856:Int)*L.total probe11+((9963:Int)*L.total mixedFringeFn+(0))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![126423,14516,0,0,43722],![19976,3932,0,13375,3932,0,5240,2675,7287,0,0,0,10480,5350,0,2060,5402],5460⟩
def priceW (a:Atom):Int:=(![126423,14516,0,0,43722] : Fin 5→Int) a.role - 19976*(a.n:Int) - 3932*(a.t:Int) - 13375*((if a.pure then a.v else 0):Int) - 3932*((if a.pure then a.g else 0):Int) - 5240*((a.h*a.mt):Int) - 2675*((a.h*a.mf):Int) + 7287*((en a.n a.h):Int) + 10480*((if a.extra then a.mt else 0):Int) + 5350*((if a.extra then a.mf else 0):Int) - 2060*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 5402*((tailCost a):Int) + 5460*(a.owners:Int) - 1872*(a.visibleRoom l:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 1872 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 1872 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P23D11X1X3X1Data.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,11⟩
def ZScore (a:Atom):Int:=(-225888:Int)*probe12 a+((46176:Int)*fringeFeeFn a+((63336:Int)*primaryFringeFn a+((9963:Int)*mixedUseFn a+(0))))
theorem sumZ (L:Ledger):L.total ZScore=(-225888:Int)*L.total probe12+((46176:Int)*L.total fringeFeeFn+((63336:Int)*L.total primaryFringeFn+((9963:Int)*L.total mixedUseFn+(0)))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![344448,225888,0,0,310149],![169416,46176,0,96252,4680,0,936,936,56472,53040,0,0,0,0,0,0,0],1872⟩
def priceZ (a:Atom):Int:=(![344448,225888,0,0,310149] : Fin 5→Int) a.role - 169416*(a.n:Int) - 46176*(a.t:Int) - 96252*((if a.pure then a.v else 0):Int) - 4680*((if a.pure then a.g else 0):Int) - 936*((a.h*a.mt):Int) - 936*((a.h*a.mf):Int) + 56472*((en a.n a.h):Int) + 53040*((a.n*a.v):Int) + 1872*(a.owners:Int) - 5460*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 5460 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 5460 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P23D11X1X3X1Data.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D11X1X3X1L22
