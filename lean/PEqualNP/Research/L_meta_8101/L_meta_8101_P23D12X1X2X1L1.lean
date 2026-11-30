import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D12X1X2X1Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D12X1X2X1Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D12X1X2X1L1
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D12X1X2X1Base
abbrev capW:Meter:=⟨2,12⟩
def WScore (a:Atom):Int:=(98728:Int)*mixedUseFn a+((130032:Int)*mixedFringeFn a+(0))
theorem sumW (L:Ledger):L.total WScore=(98728:Int)*L.total mixedUseFn+((130032:Int)*L.total mixedFringeFn+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![383388,16512,0,0,80324],![12384,49364,6192,0,37152,0,6192,0,4128,0,0,0,28896,0,0,21328,0],0⟩
def priceW (a:Atom):Int:=(![383388,16512,0,0,80324] : Fin 5→Int) a.role - 12384*(a.n:Int) - 49364*(a.t:Int) - 6192*((if a.pure then a.h else 0):Int) - 37152*((if a.pure then a.g else 0):Int) - 6192*((a.h*a.mt):Int) + 4128*((en a.n a.h):Int) + 28896*((if a.extra then a.mt else 0):Int) - 21328*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) - 15308*(a.visibleRoom l:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 15308 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 15308 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P23D12X1X2X1Data.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,12⟩
def ZScore (a:Atom):Int:=(741171:Int)*probe0 a+((164924:Int)*fringeFeeFn a+((221434:Int)*primaryFringeFn a+((130032:Int)*mixedUseFn a+((98728:Int)*mixedFringeFn a+(0)))))
theorem sumZ (L:Ledger):L.total ZScore=(741171:Int)*L.total probe0+((164924:Int)*L.total fringeFeeFn+((221434:Int)*L.total primaryFringeFn+((130032:Int)*L.total mixedUseFn+((98728:Int)*L.total mixedFringeFn+(0))))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![1073322,465472,0,0,601782],![277944,164924,0,163608,82791,0,40902,40902,111704,0,12318,0,0,0,0,98728,0],15308⟩
def priceZ (a:Atom):Int:=(![1073322,465472,0,0,601782] : Fin 5→Int) a.role - 277944*(a.n:Int) - 164924*(a.t:Int) - 163608*((if a.pure then a.v else 0):Int) - 82791*((if a.pure then a.g else 0):Int) - 40902*((a.h*a.mt):Int) - 40902*((a.h*a.mf):Int) + 111704*((en a.n a.h):Int) + 12318*((ce a.t a.g):Int) - 98728*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 15308*(a.owners:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P23D12X1X2X1Data.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D12X1X2X1L1
