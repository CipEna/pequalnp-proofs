import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D11X1X3X1L9
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D11X1X3X1Base
abbrev capW:Meter:=⟨2,11⟩
def WScore (a:Atom):Int:=(670:Int)*mixedFringeFn a+(0)
theorem sumW (L:Ledger):L.total WScore=(670:Int)*L.total mixedFringeFn+(0):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![71400,6000,0,0,21000],![10200,800,3250,7330,0,0,3000,1550,3500,0,0,0,6000,2100,0,0,0],4200⟩
def priceW (a:Atom):Int:=(![71400,6000,0,0,21000] : Fin 5→Int) a.role - 10200*(a.n:Int) - 800*(a.t:Int) - 3250*((if a.pure then a.h else 0):Int) - 7330*((if a.pure then a.v else 0):Int) - 3000*((a.h*a.mt):Int) - 1550*((a.h*a.mf):Int) + 3500*((en a.n a.h):Int) + 6000*((if a.extra then a.mt else 0):Int) + 2100*((if a.extra then a.mf else 0):Int) + 4200*(a.owners:Int) - 670*(a.visibleRoom l:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 670 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 670 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P23D11X1X3X1Data.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,11⟩
def ZScore (a:Atom):Int:=(96584:Int)*probe1 a+((-1814:Int)*probe2 a+((-279570:Int)*probe3 a+((14986:Int)*primaryFringeFn a+((670:Int)*mixedUseFn a+(0)))))
theorem sumZ (L:Ledger):L.total ZScore=(96584:Int)*L.total probe1+((-1814:Int)*L.total probe2+((-279570:Int)*L.total probe3+((14986:Int)*L.total primaryFringeFn+((670:Int)*L.total mixedUseFn+(0))))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![929966,267542,0,0,219152],![163506,1814,0,160450,3628,0,26344,26344,81753,58367,0,0,0,0,0,0,23623],670⟩
def priceZ (a:Atom):Int:=(![929966,267542,0,0,219152] : Fin 5→Int) a.role - 163506*(a.n:Int) - 1814*(a.t:Int) - 160450*((if a.pure then a.v else 0):Int) - 3628*((if a.pure then a.g else 0):Int) - 26344*((a.h*a.mt):Int) - 26344*((a.h*a.mf):Int) + 81753*((en a.n a.h):Int) + 58367*((a.n*a.v):Int) + 23623*((tailCost a):Int) + 670*(a.owners:Int) - 4200*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 4200 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 4200 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P23D11X1X3X1Data.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D11X1X3X1L9
