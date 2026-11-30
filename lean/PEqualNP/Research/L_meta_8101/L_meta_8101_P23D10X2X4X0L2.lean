import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X2X4X0Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X2X4X0Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D10X2X4X0L2
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D10X2X4X0Base
abbrev capW:Meter:=⟨4,10⟩
def WScore (a:Atom):Int:=(108:Int)*mixedUseFn a+((99:Int)*mixedFringeFn a+(0))
theorem sumW (L:Ledger):L.total WScore=(108:Int)*L.total mixedUseFn+((99:Int)*L.total mixedFringeFn+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![1620,216,0,0,432],![252,54,45,351,45,0,54,54,90,0,0,0,108,0,0,0,0],54⟩
def priceW (a:Atom):Int:=(![1620,216,0,0,432] : Fin 5→Int) a.role - 252*(a.n:Int) - 54*(a.t:Int) - 45*((if a.pure then a.h else 0):Int) - 351*((if a.pure then a.v else 0):Int) - 45*((if a.pure then a.g else 0):Int) - 54*((a.h*a.mt):Int) - 54*((a.h*a.mf):Int) + 90*((en a.n a.h):Int) + 108*((if a.extra then a.mt else 0):Int) + 54*(a.owners:Int) - 9*(a.visibleRoom l:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 9 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 9 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P23D10X2X4X0Data.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨2,2⟩
def ZScore (a:Atom):Int:=(1669:Int)*primaryTagFn a+((99:Int)*mixedUseFn a+((108:Int)*mixedFringeFn a+(0)))
theorem sumZ (L:Ledger):L.total ZScore=(1669:Int)*L.total primaryTagFn+((99:Int)*L.total mixedUseFn+((108:Int)*L.total mixedFringeFn+(0))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![15933,6426,0,0,6705],![5355,720,0,2089,216,0,540,383,1544,0,0,189,0,0,0,0,0],9⟩
def priceZ (a:Atom):Int:=(![15933,6426,0,0,6705] : Fin 5→Int) a.role - 5355*(a.n:Int) - 720*(a.t:Int) - 2089*((if a.pure then a.v else 0):Int) - 216*((if a.pure then a.g else 0):Int) - 540*((a.h*a.mt):Int) - 383*((a.h*a.mf):Int) + 1544*((en a.n a.h):Int) + 189*((a.t*a.b):Int) + 9*(a.owners:Int) - 54*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 54 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 54 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P23D10X2X4X0Data.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D10X2X4X0L2
