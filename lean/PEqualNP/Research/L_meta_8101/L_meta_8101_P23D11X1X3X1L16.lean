import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D11X1X3X1L16
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D11X1X3X1Base
abbrev capW:Meter:=⟨3,11⟩
def WScore (a:Atom):Int:=(-1423:Int)*probe10 a+((-3399:Int)*probe11 a+((-14466:Int)*probe15 a+((6798:Int)*mixedUseFn a+((1064:Int)*mixedFringeFn a+(0)))))
theorem sumW (L:Ledger):L.total WScore=(-1423:Int)*L.total probe10+((-3399:Int)*L.total probe11+((-14466:Int)*L.total probe15+((6798:Int)*L.total mixedUseFn+((1064:Int)*L.total mixedFringeFn+(0))))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![15117,3109,0,0,6798],![5665,3399,0,0,507,0,0,0,2266,0,0,0,0,0,0,338,0],2556⟩
def priceW (a:Atom):Int:=(![15117,3109,0,0,6798] : Fin 5→Int) a.role - 5665*(a.n:Int) - 3399*(a.t:Int) - 507*((if a.pure then a.g else 0):Int) + 2266*((en a.n a.h):Int) - 338*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 2556*(a.owners:Int) - 169*(a.visibleRoom l:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 169 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 169 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P23D11X1X3X1Data.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,11⟩
def ZScore (a:Atom):Int:=(3807:Int)*probe16 a+((21886:Int)*probe17 a+((33113:Int)*primaryFringeFn a+((1064:Int)*mixedUseFn a+((6798:Int)*mixedFringeFn a+(0)))))
theorem sumZ (L:Ledger):L.total ZScore=(3807:Int)*L.total probe16+((21886:Int)*L.total probe17+((33113:Int)*L.total primaryFringeFn+((1064:Int)*L.total mixedUseFn+((6798:Int)*L.total mixedFringeFn+(0))))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![100910,60546,0,0,54334],![33983,532,0,13819,399,532,3275,3275,10091,435,0,0,0,0,0,0,0],169⟩
def priceZ (a:Atom):Int:=(![100910,60546,0,0,54334] : Fin 5→Int) a.role - 33983*(a.n:Int) - 532*(a.t:Int) - 13819*((if a.pure then a.v else 0):Int) - 399*((if a.pure then a.g else 0):Int) - 532*((if a.pure then a.b else 0):Int) - 3275*((a.h*a.mt):Int) - 3275*((a.h*a.mf):Int) + 10091*((en a.n a.h):Int) + 435*((a.n*a.v):Int) + 169*(a.owners:Int) - 2556*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 2556 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 2556 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P23D11X1X3X1Data.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D11X1X3X1L16
