import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D11X1X3X1L17
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D11X1X3X1Base
abbrev capW:Meter:=⟨3,11⟩
def WScore (a:Atom):Int:=(-29862:Int)*probe11 a+((-96180:Int)*probe15 a+((64764:Int)*probe18 a+((77364:Int)*mixedUseFn a+((1134:Int)*mixedFringeFn a+(0)))))
theorem sumW (L:Ledger):L.total WScore=(-29862:Int)*L.total probe11+((-96180:Int)*L.total probe15+((64764:Int)*L.total probe18+((77364:Int)*L.total mixedUseFn+((1134:Int)*L.total mixedFringeFn+(0))))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![134820,14588,0,0,25200],![11718,38682,1764,4410,9072,0,882,882,0,0,0,0,1764,1764,0,8694,2646],4424⟩
def priceW (a:Atom):Int:=(![134820,14588,0,0,25200] : Fin 5→Int) a.role - 11718*(a.n:Int) - 38682*(a.t:Int) - 1764*((if a.pure then a.h else 0):Int) - 4410*((if a.pure then a.v else 0):Int) - 9072*((if a.pure then a.g else 0):Int) - 882*((a.h*a.mt):Int) - 882*((a.h*a.mf):Int) + 1764*((if a.extra then a.mt else 0):Int) + 1764*((if a.extra then a.mf else 0):Int) - 8694*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 2646*((tailCost a):Int) + 4424*(a.owners:Int) - 378*(a.visibleRoom l:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 378 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 378 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P23D11X1X3X1Data.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,11⟩
def ZScore (a:Atom):Int:=(66896:Int)*probe13 a+((114264:Int)*probe16 a+((-61662:Int)*probe17 a+((1458:Int)*primaryFringeFn a+((1134:Int)*mixedUseFn a+((77364:Int)*mixedFringeFn a+(0))))))
theorem sumZ (L:Ledger):L.total ZScore=(66896:Int)*L.total probe13+((114264:Int)*L.total probe16+((-61662:Int)*L.total probe17+((1458:Int)*L.total primaryFringeFn+((1134:Int)*L.total mixedUseFn+((77364:Int)*L.total mixedFringeFn+(0)))))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![71868,1998,0,0,2592],![1458,810,0,0,0,55892,324,324,729,0,0,162,0,0,0,0,0],378⟩
def priceZ (a:Atom):Int:=(![71868,1998,0,0,2592] : Fin 5→Int) a.role - 1458*(a.n:Int) - 810*(a.t:Int) - 55892*((if a.pure then a.b else 0):Int) - 324*((a.h*a.mt):Int) - 324*((a.h*a.mf):Int) + 729*((en a.n a.h):Int) + 162*((a.t*a.b):Int) + 378*(a.owners:Int) - 4424*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 4424 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 4424 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P23D11X1X3X1Data.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D11X1X3X1L17
