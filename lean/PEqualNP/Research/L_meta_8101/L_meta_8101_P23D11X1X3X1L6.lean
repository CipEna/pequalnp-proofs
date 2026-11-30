import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D11X1X3X1L6
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D11X1X3X1Base
abbrev capW:Meter:=⟨2,11⟩
def WScore (a:Atom):Int:=(-140:Int)*probe6 a+((-70:Int)*probe7 a+((35:Int)*mixedFringeFn a+(0)))
theorem sumW (L:Ledger):L.total WScore=(-140:Int)*L.total probe6+((-70:Int)*L.total probe7+((35:Int)*L.total mixedFringeFn+(0))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![315,0,0,0,0],![0,0,35,0,0,0,0,0,0,0,0,0,0,0,0,35,0],0⟩
def priceW (a:Atom):Int:=(![315,0,0,0,0] : Fin 5→Int) a.role - 35*((if a.pure then a.h else 0):Int) - 35*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P23D11X1X3X1Data.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,11⟩
def ZScore (a:Atom):Int:=(10:Int)*probe5 a+((35:Int)*mixedUseFn a+(0))
theorem sumZ (L:Ledger):L.total ZScore=(10:Int)*L.total probe5+((35:Int)*L.total mixedUseFn+(0)):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![39,0,0,0,0],![0,13,0,0,2,11,0,0,0,0,1,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![39,0,0,0,0] : Fin 5→Int) a.role - 13*(a.t:Int) - 2*((if a.pure then a.g else 0):Int) - 11*((if a.pure then a.b else 0):Int) + 1*((ce a.t a.g):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P23D11X1X3X1Data.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D11X1X3X1L6
