import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D12X1X3X0Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D12X1X3X0L0
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D12X1X3X0Base
abbrev capW:Meter:=⟨3,12⟩
def WScore (a:Atom):Int:=(91392:Int)*mixedUseFn a+(0)
theorem sumW (L:Ledger):L.total WScore=(91392:Int)*L.total mixedUseFn+(0):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![478365,23870,0,0,112848],![35410,37790,12260,135457,12765,0,13270,13270,9195,0,0,0,31985,0,0,0,7825],14280⟩
def priceW (a:Atom):Int:=(![478365,23870,0,0,112848] : Fin 5→Int) a.role - 35410*(a.n:Int) - 37790*(a.t:Int) - 12260*((if a.pure then a.h else 0):Int) - 135457*((if a.pure then a.v else 0):Int) - 12765*((if a.pure then a.g else 0):Int) - 13270*((a.h*a.mt):Int) - 13270*((a.h*a.mf):Int) + 9195*((en a.n a.h):Int) + 31985*((if a.extra then a.mt else 0):Int) + 7825*((tailCost a):Int) + 14280*(a.owners:Int) - 5463*(a.visibleRoom l:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 5463 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 5463 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (scanRowsSound (m:=l) (pay:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,12⟩
def ZScore (a:Atom):Int:=(91392:Int)*mixedFringeFn a+(0)
theorem sumZ (L:Ledger):L.total ZScore=(91392:Int)*L.total mixedFringeFn+(0):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![287742,53334,0,0,89964],![34272,9282,0,32130,0,0,9282,9282,11424,0,0,0,0,0,0,0,0],5463⟩
def priceZ (a:Atom):Int:=(![287742,53334,0,0,89964] : Fin 5→Int) a.role - 34272*(a.n:Int) - 9282*(a.t:Int) - 32130*((if a.pure then a.v else 0):Int) - 9282*((a.h*a.mt):Int) - 9282*((a.h*a.mf):Int) + 11424*((en a.n a.h):Int) + 5463*(a.owners:Int) - 14280*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 14280 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 14280 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (scanRowsSound (m:=r) (pay:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D12X1X3X0L0
