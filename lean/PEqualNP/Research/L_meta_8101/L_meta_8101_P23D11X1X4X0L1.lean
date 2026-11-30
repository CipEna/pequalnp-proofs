import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X4X0Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D11X1X4X0L1
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D11X1X4X0Base
abbrev capW:Meter:=⟨4,11⟩
def WScore (a:Atom):Int:=(-15360:Int)*probe0 a+((13440:Int)*mixedUseFn a+(0))
theorem sumW (L:Ledger):L.total WScore=(-15360:Int)*L.total probe0+((13440:Int)*L.total mixedUseFn+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![46620,9760,0,0,15360],![10120,5060,1220,21056,1220,0,700,700,3140,0,0,0,1400,0,0,0,1400],2100⟩
def priceW (a:Atom):Int:=(![46620,9760,0,0,15360] : Fin 5→Int) a.role - 10120*(a.n:Int) - 5060*(a.t:Int) - 1220*((if a.pure then a.h else 0):Int) - 21056*((if a.pure then a.v else 0):Int) - 1220*((if a.pure then a.g else 0):Int) - 700*((a.h*a.mt):Int) - 700*((a.h*a.mf):Int) + 3140*((en a.n a.h):Int) + 1400*((if a.extra then a.mt else 0):Int) + 1400*((tailCost a):Int) + 2100*(a.owners:Int) - 244*(a.visibleRoom l:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 244 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 244 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (scanRowsSound (m:=l) (pay:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,11⟩
def ZScore (a:Atom):Int:=(13440:Int)*mixedFringeFn a+(0)
theorem sumZ (L:Ledger):L.total ZScore=(13440:Int)*L.total mixedFringeFn+(0):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![42315,8962,0,0,13230],![5040,1365,0,4725,0,0,1365,1365,1680,0,0,0,0,0,0,0,0],244⟩
def priceZ (a:Atom):Int:=(![42315,8962,0,0,13230] : Fin 5→Int) a.role - 5040*(a.n:Int) - 1365*(a.t:Int) - 4725*((if a.pure then a.v else 0):Int) - 1365*((a.h*a.mt):Int) - 1365*((a.h*a.mf):Int) + 1680*((en a.n a.h):Int) + 244*(a.owners:Int) - 2100*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 2100 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 2100 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (scanRowsSound (m:=r) (pay:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D11X1X4X0L1
