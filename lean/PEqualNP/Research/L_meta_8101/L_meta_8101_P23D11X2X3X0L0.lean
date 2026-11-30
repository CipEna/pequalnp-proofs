import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X2X3X0Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X2X3X0Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D11X2X3X0L0
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D11X2X3X0Base
abbrev capW:Meter:=⟨3,11⟩
def WScore (a:Atom):Int:=(40546:Int)*probe0 a+((1323:Int)*mixedUseFn a+(0))
theorem sumW (L:Ledger):L.total WScore=(40546:Int)*L.total probe0+((1323:Int)*L.total mixedUseFn+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![114770,16986,0,0,59451],![11471,11422,7565,8596,10080,0,3027,1516,2831,0,0,3790,9228,0,0,0,0],147⟩
def priceW (a:Atom):Int:=(![114770,16986,0,0,59451] : Fin 5→Int) a.role - 11471*(a.n:Int) - 11422*(a.t:Int) - 7565*((if a.pure then a.h else 0):Int) - 8596*((if a.pure then a.v else 0):Int) - 10080*((if a.pure then a.g else 0):Int) - 3027*((a.h*a.mt):Int) - 1516*((a.h*a.mf):Int) + 2831*((en a.n a.h):Int) + 3790*((a.t*a.b):Int) + 9228*((if a.extra then a.mt else 0):Int) + 147*(a.owners:Int) - 2016*(a.visibleRoom l:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 2016 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 2016 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P23D11X2X3X0Data.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨2,11⟩
def ZScore (a:Atom):Int:=(1323:Int)*mixedFringeFn a+(0)
theorem sumZ (L:Ledger):L.total ZScore=(1323:Int)*L.total mixedFringeFn+(0):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![15120,1512,0,0,4536],![2520,0,0,2205,0,0,504,504,756,0,0,0,0,0,0,0,0],2016⟩
def priceZ (a:Atom):Int:=(![15120,1512,0,0,4536] : Fin 5→Int) a.role - 2520*(a.n:Int) - 2205*((if a.pure then a.v else 0):Int) - 504*((a.h*a.mt):Int) - 504*((a.h*a.mf):Int) + 756*((en a.n a.h):Int) + 2016*(a.owners:Int) - 147*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 147 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 147 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P23D11X2X3X0Data.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D11X2X3X0L0
