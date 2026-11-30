import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X2X3X1Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X2X3X1Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D10X2X3X1L3
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D10X2X3X1Base
abbrev capW:Meter:=⟨3,10⟩
def WScore (a:Atom):Int:=(420:Int)*mixedUseFn a+((186:Int)*mixedFringeFn a+(0))
theorem sumW (L:Ledger):L.total WScore=(420:Int)*L.total mixedUseFn+((186:Int)*L.total mixedFringeFn+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![2424,540,0,0,660],![500,210,45,60,198,0,60,15,230,0,0,0,120,30,0,186,0],0⟩
def priceW (a:Atom):Int:=(![2424,540,0,0,660] : Fin 5→Int) a.role - 500*(a.n:Int) - 210*(a.t:Int) - 45*((if a.pure then a.h else 0):Int) - 60*((if a.pure then a.v else 0):Int) - 198*((if a.pure then a.g else 0):Int) - 60*((a.h*a.mt):Int) - 15*((a.h*a.mf):Int) + 230*((en a.n a.h):Int) + 120*((if a.extra then a.mt else 0):Int) + 30*((if a.extra then a.mf else 0):Int) - 186*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P23D10X2X3X1Data.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨2,10⟩
def ZScore (a:Atom):Int:=(560:Int)*fringeFeeFn a+((1722:Int)*primaryFringeFn a+((2688:Int)*primaryTagFn a+((186:Int)*mixedUseFn a+((420:Int)*mixedFringeFn a+(0)))))
theorem sumZ (L:Ledger):L.total ZScore=(560:Int)*L.total fringeFeeFn+((1722:Int)*L.total primaryFringeFn+((2688:Int)*L.total primaryTagFn+((186:Int)*L.total mixedUseFn+((420:Int)*L.total mixedFringeFn+(0))))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![17136,8064,0,0,7878],![6720,672,0,3360,0,56,336,672,1344,84,0,28,0,0,0,504,0],0⟩
def priceZ (a:Atom):Int:=(![17136,8064,0,0,7878] : Fin 5→Int) a.role - 6720*(a.n:Int) - 672*(a.t:Int) - 3360*((if a.pure then a.v else 0):Int) - 56*((if a.pure then a.b else 0):Int) - 336*((a.h*a.mt):Int) - 672*((a.h*a.mf):Int) + 1344*((en a.n a.h):Int) + 84*((a.n*a.v):Int) + 28*((a.t*a.b):Int) - 504*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P23D10X2X3X1Data.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D10X2X3X1L3
