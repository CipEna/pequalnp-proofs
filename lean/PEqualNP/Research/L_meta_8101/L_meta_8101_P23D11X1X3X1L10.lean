import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D11X1X3X1L10
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D11X1X3X1Base
abbrev capW:Meter:=⟨2,11⟩
def WScore (a:Atom):Int:=(6908:Int)*mixedUseFn a+((144184:Int)*mixedFringeFn a+(0))
theorem sumW (L:Ledger):L.total WScore=(6908:Int)*L.total mixedUseFn+((144184:Int)*L.total mixedFringeFn+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![477342,62128,0,0,179476],![70028,42936,7052,19750,39968,0,11292,4798,31064,0,0,0,22584,9596,0,25650,0],7900⟩
def priceW (a:Atom):Int:=(![477342,62128,0,0,179476] : Fin 5→Int) a.role - 70028*(a.n:Int) - 42936*(a.t:Int) - 7052*((if a.pure then a.h else 0):Int) - 19750*((if a.pure then a.v else 0):Int) - 39968*((if a.pure then a.g else 0):Int) - 11292*((a.h*a.mt):Int) - 4798*((a.h*a.mf):Int) + 31064*((en a.n a.h):Int) + 22584*((if a.extra then a.mt else 0):Int) + 9596*((if a.extra then a.mf else 0):Int) - 25650*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 7900*(a.owners:Int) - 14318*(a.visibleRoom l:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 14318 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 14318 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P23D11X1X3X1Data.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,11⟩
def ZScore (a:Atom):Int:=(-204420:Int)*probe1 a+((76036:Int)*probe9 a+((144184:Int)*mixedUseFn a+((6908:Int)*mixedFringeFn a+(0))))
theorem sumZ (L:Ledger):L.total ZScore=(-204420:Int)*L.total probe1+((76036:Int)*L.total probe9+((144184:Int)*L.total mixedUseFn+((6908:Int)*L.total mixedFringeFn+(0)))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![557948,204420,0,0,218738],![162697,72092,24441,92828,15800,0,7159,7159,60487,43205,0,0,0,0,0,0,0],14318⟩
def priceZ (a:Atom):Int:=(![557948,204420,0,0,218738] : Fin 5→Int) a.role - 162697*(a.n:Int) - 72092*(a.t:Int) - 24441*((if a.pure then a.h else 0):Int) - 92828*((if a.pure then a.v else 0):Int) - 15800*((if a.pure then a.g else 0):Int) - 7159*((a.h*a.mt):Int) - 7159*((a.h*a.mf):Int) + 60487*((en a.n a.h):Int) + 43205*((a.n*a.v):Int) + 14318*(a.owners:Int) - 7900*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 7900 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 7900 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P23D11X1X3X1Data.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D11X1X3X1L10
