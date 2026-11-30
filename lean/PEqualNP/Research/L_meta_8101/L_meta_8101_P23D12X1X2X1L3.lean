import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D12X1X2X1Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D12X1X2X1Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D12X1X2X1L3
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D12X1X2X1Base
abbrev capW:Meter:=⟨2,12⟩
def WScore (a:Atom):Int:=(4428:Int)*mixedUseFn a+((10209:Int)*mixedFringeFn a+(0))
theorem sumW (L:Ledger):L.total WScore=(4428:Int)*L.total mixedUseFn+((10209:Int)*L.total mixedFringeFn+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![45387,1476,0,0,11070],![2952,2214,2214,0,1845,0,1476,0,738,0,0,0,3690,0,0,1230,0],1476⟩
def priceW (a:Atom):Int:=(![45387,1476,0,0,11070] : Fin 5→Int) a.role - 2952*(a.n:Int) - 2214*(a.t:Int) - 2214*((if a.pure then a.h else 0):Int) - 1845*((if a.pure then a.g else 0):Int) - 1476*((a.h*a.mt):Int) + 738*((en a.n a.h):Int) + 3690*((if a.extra then a.mt else 0):Int) - 1230*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 1476*(a.owners:Int) - 1353*(a.visibleRoom l:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 1353 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 1353 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P23D12X1X2X1Data.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,12⟩
def ZScore (a:Atom):Int:=(-11108:Int)*probe0 a+((-70630:Int)*probe1 a+((15955:Int)*fringeFeeFn a+((12098:Int)*primaryFringeFn a+((10209:Int)*mixedUseFn a+((4428:Int)*mixedFringeFn a+(0))))))
theorem sumZ (L:Ledger):L.total ZScore=(-11108:Int)*L.total probe0+((-70630:Int)*L.total probe1+((15955:Int)*L.total fringeFeeFn+((12098:Int)*L.total primaryFringeFn+((10209:Int)*L.total mixedUseFn+((4428:Int)*L.total mixedFringeFn+(0)))))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![133725,13600,0,0,22929],![12098,9205,0,2615,760,31560,789,789,5523,0,0,15780,0,0,0,0,0],1353⟩
def priceZ (a:Atom):Int:=(![133725,13600,0,0,22929] : Fin 5→Int) a.role - 12098*(a.n:Int) - 9205*(a.t:Int) - 2615*((if a.pure then a.v else 0):Int) - 760*((if a.pure then a.g else 0):Int) - 31560*((if a.pure then a.b else 0):Int) - 789*((a.h*a.mt):Int) - 789*((a.h*a.mf):Int) + 5523*((en a.n a.h):Int) + 15780*((a.t*a.b):Int) + 1353*(a.owners:Int) - 1476*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 1476 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 1476 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P23D12X1X2X1Data.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D12X1X2X1L3
