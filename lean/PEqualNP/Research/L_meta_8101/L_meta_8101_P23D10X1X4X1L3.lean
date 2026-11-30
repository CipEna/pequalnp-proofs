import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X1X4X1Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X1X4X1Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D10X1X4X1L3
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D10X1X4X1Base
abbrev capW:Meter:=⟨4,2⟩
def WScore (a:Atom):Int:=(-1674:Int)*probe1 a+((2214:Int)*probe2 a+((2916:Int)*mixedUseFn a+(0)))
theorem sumW (L:Ledger):L.total WScore=(-1674:Int)*L.total probe1+((2214:Int)*L.total probe2+((2916:Int)*L.total mixedUseFn+(0))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![15876,0,0,0,4536],![3186,1458,324,2268,1296,0,324,324,1242,0,0,0,513,513,0,0,135],972⟩
def priceW (a:Atom):Int:=(![15876,0,0,0,4536] : Fin 5→Int) a.role - 3186*(a.n:Int) - 1458*(a.t:Int) - 324*((if a.pure then a.h else 0):Int) - 2268*((if a.pure then a.v else 0):Int) - 1296*((if a.pure then a.g else 0):Int) - 324*((a.h*a.mt):Int) - 324*((a.h*a.mf):Int) + 1242*((en a.n a.h):Int) + 513*((if a.extra then a.mt else 0):Int) + 513*((if a.extra then a.mf else 0):Int) + 135*((tailCost a):Int) + 972*(a.owners:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P23D10X1X4X1Data.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,10⟩
def ZScore (a:Atom):Int:=(2520:Int)*probe0 a+((516:Int)*fringeFeeFn a+((8550:Int)*primaryFringeFn a+((2916:Int)*mixedFringeFn a+(0))))
theorem sumZ (L:Ledger):L.total ZScore=(2520:Int)*L.total probe0+((516:Int)*L.total fringeFeeFn+((8550:Int)*L.total primaryFringeFn+((2916:Int)*L.total mixedFringeFn+(0)))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![43794,15498,0,0,18090],![8550,2206,0,4646,1462,0,1304,910,3015,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![43794,15498,0,0,18090] : Fin 5→Int) a.role - 8550*(a.n:Int) - 2206*(a.t:Int) - 4646*((if a.pure then a.v else 0):Int) - 1462*((if a.pure then a.g else 0):Int) - 1304*((a.h*a.mt):Int) - 910*((a.h*a.mf):Int) + 3015*((en a.n a.h):Int) - 972*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 972 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 972 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P23D10X1X4X1Data.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D10X1X4X1L3
