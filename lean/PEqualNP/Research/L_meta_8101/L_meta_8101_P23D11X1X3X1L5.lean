import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D11X1X3X1L5
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D11X1X3X1Base
abbrev capW:Meter:=⟨2,11⟩
def WScore (a:Atom):Int:=(-119469:Int)*probe6 a+((48027:Int)*probe7 a+((-123612:Int)*probe8 a+((1456:Int)*mixedUseFn a+(0))))
theorem sumW (L:Ledger):L.total WScore=(-119469:Int)*L.total probe6+((48027:Int)*L.total probe7+((-123612:Int)*L.total probe8+((1456:Int)*L.total mixedUseFn+(0)))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![421809,150638,0,0,163094],![102877,3345,46288,8695,0,0,3478,1739,27425,0,0,0,6956,3478,0,41606,6956],133⟩
def priceW (a:Atom):Int:=(![421809,150638,0,0,163094] : Fin 5→Int) a.role - 102877*(a.n:Int) - 3345*(a.t:Int) - 46288*((if a.pure then a.h else 0):Int) - 8695*((if a.pure then a.v else 0):Int) - 3478*((a.h*a.mt):Int) - 1739*((a.h*a.mf):Int) + 27425*((en a.n a.h):Int) + 6956*((if a.extra then a.mt else 0):Int) + 3478*((if a.extra then a.mf else 0):Int) - 41606*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 6956*((tailCost a):Int) + 133*(a.owners:Int) - 1204*(a.visibleRoom l:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 1204 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 1204 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P23D11X1X3X1Data.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,11⟩
def ZScore (a:Atom):Int:=(308:Int)*probe5 a+((1456:Int)*mixedFringeFn a+(0))
theorem sumZ (L:Ledger):L.total ZScore=(308:Int)*L.total probe5+((1456:Int)*L.total mixedFringeFn+(0)):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![9282,1288,0,0,3164],![1876,42,0,1099,0,308,308,308,644,0,0,0,0,0,0,0,0],1204⟩
def priceZ (a:Atom):Int:=(![9282,1288,0,0,3164] : Fin 5→Int) a.role - 1876*(a.n:Int) - 42*(a.t:Int) - 1099*((if a.pure then a.v else 0):Int) - 308*((if a.pure then a.b else 0):Int) - 308*((a.h*a.mt):Int) - 308*((a.h*a.mf):Int) + 644*((en a.n a.h):Int) + 1204*(a.owners:Int) - 133*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 133 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 133 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P23D11X1X3X1Data.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D11X1X3X1L5
