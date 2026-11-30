import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X2X3X1Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X2X3X1Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D10X2X3X1L2
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D10X2X3X1Base
abbrev capW:Meter:=⟨2,10⟩
def WScore (a:Atom):Int:=(-4972626:Int)*probe0 a+((780416:Int)*mixedUseFn a+((2166528:Int)*mixedFringeFn a+(0)))
theorem sumW (L:Ledger):L.total WScore=(-4972626:Int)*L.total probe0+((780416:Int)*L.total mixedUseFn+((2166528:Int)*L.total mixedFringeFn+(0))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![23259717,2468436,0,0,6403708],![2509932,2019024,2463852,423525,119856,0,297324,84705,1234218,0,59928,0,594648,169410,0,2166528,0],41496⟩
def priceW (a:Atom):Int:=(![23259717,2468436,0,0,6403708] : Fin 5→Int) a.role - 2509932*(a.n:Int) - 2019024*(a.t:Int) - 2463852*((if a.pure then a.h else 0):Int) - 423525*((if a.pure then a.v else 0):Int) - 119856*((if a.pure then a.g else 0):Int) - 297324*((a.h*a.mt):Int) - 84705*((a.h*a.mf):Int) + 1234218*((en a.n a.h):Int) + 59928*((ce a.t a.g):Int) + 594648*((if a.extra then a.mt else 0):Int) + 169410*((if a.extra then a.mf else 0):Int) - 2166528*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 41496*(a.owners:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P23D10X2X3X1Data.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨2,10⟩
def ZScore (a:Atom):Int:=(419328:Int)*primaryTagFn a+((2166528:Int)*mixedUseFn a+((780416:Int)*mixedFringeFn a+(0)))
theorem sumZ (L:Ledger):L.total ZScore=(419328:Int)*L.total primaryTagFn+((2166528:Int)*L.total mixedUseFn+((780416:Int)*L.total mixedFringeFn+(0))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![7443072,2515968,0,0,1956864],![1817088,1083264,0,698880,384384,302848,139776,139776,559104,81536,192192,0,0,0,0,98280,0],0⟩
def priceZ (a:Atom):Int:=(![7443072,2515968,0,0,1956864] : Fin 5→Int) a.role - 1817088*(a.n:Int) - 1083264*(a.t:Int) - 698880*((if a.pure then a.v else 0):Int) - 384384*((if a.pure then a.g else 0):Int) - 302848*((if a.pure then a.b else 0):Int) - 139776*((a.h*a.mt):Int) - 139776*((a.h*a.mf):Int) + 559104*((en a.n a.h):Int) + 81536*((a.n*a.v):Int) + 192192*((ce a.t a.g):Int) - 98280*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) - 41496*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 41496 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 41496 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P23D10X2X3X1Data.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D10X2X3X1L2
