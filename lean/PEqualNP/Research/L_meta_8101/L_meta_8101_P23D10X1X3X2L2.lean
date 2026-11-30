import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X1X3X2Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X1X3X2Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D10X1X3X2L2
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D10X1X3X2Base
abbrev capW:Meter:=⟨3,10⟩
def WScore (a:Atom):Int:=(192:Int)*mixedUseFn a+((108:Int)*mixedFringeFn a+(0))
theorem sumW (L:Ledger):L.total WScore=(192:Int)*L.total mixedUseFn+((108:Int)*L.total mixedFringeFn+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![1638,192,0,0,384],![240,96,72,0,90,0,48,0,96,0,0,0,96,0,0,84,0],48⟩
def priceW (a:Atom):Int:=(![1638,192,0,0,384] : Fin 5→Int) a.role - 240*(a.n:Int) - 96*(a.t:Int) - 72*((if a.pure then a.h else 0):Int) - 90*((if a.pure then a.g else 0):Int) - 48*((a.h*a.mt):Int) + 96*((en a.n a.h):Int) + 96*((if a.extra then a.mt else 0):Int) - 84*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 48*(a.owners:Int) - 6*(a.visibleRoom l:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 6 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 6 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P23D10X1X3X2Data.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,10⟩
def ZScore (a:Atom):Int:=(-3918:Int)*probe0 a+((399:Int)*tagFeeFn a+((3392:Int)*primaryTagFn a+((108:Int)*mixedUseFn a+((192:Int)*mixedFringeFn a+(0)))))
theorem sumZ (L:Ledger):L.total ZScore=(-3918:Int)*L.total probe0+((399:Int)*L.total tagFeeFn+((3392:Int)*L.total primaryTagFn+((108:Int)*L.total mixedUseFn+((192:Int)*L.total mixedFringeFn+(0))))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![38862,13566,0,0,14352],![11628,894,0,972,990,0,1938,3,3391,646,495,0,0,0,0,278,0],6⟩
def priceZ (a:Atom):Int:=(![38862,13566,0,0,14352] : Fin 5→Int) a.role - 11628*(a.n:Int) - 894*(a.t:Int) - 972*((if a.pure then a.v else 0):Int) - 990*((if a.pure then a.g else 0):Int) - 1938*((a.h*a.mt):Int) - 3*((a.h*a.mf):Int) + 3391*((en a.n a.h):Int) + 646*((a.n*a.v):Int) + 495*((ce a.t a.g):Int) - 278*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 6*(a.owners:Int) - 48*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 48 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 48 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P23D10X1X3X2Data.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D10X1X3X2L2
