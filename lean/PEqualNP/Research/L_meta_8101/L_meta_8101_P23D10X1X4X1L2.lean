import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X1X4X1Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X1X4X1Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D10X1X4X1L2
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D10X1X4X1Base
abbrev capW:Meter:=⟨3,2⟩
def WScore (a:Atom):Int:=(-61992:Int)*probe1 a+((531714:Int)*probe2 a+((110888:Int)*primaryTagFn a+((315444:Int)*mixedUseFn a+((72324:Int)*mixedFringeFn a+(0)))))
theorem sumW (L:Ledger):L.total WScore=(-61992:Int)*L.total probe1+((531714:Int)*L.total probe2+((110888:Int)*L.total primaryTagFn+((315444:Int)*L.total mixedUseFn+((72324:Int)*L.total mixedFringeFn+(0))))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![1675056,0,0,0,614370],![562710,157722,192162,61992,6888,0,10332,10332,154969,0,0,0,20664,20664,0,0,0],30996⟩
def priceW (a:Atom):Int:=(![1675056,0,0,0,614370] : Fin 5→Int) a.role - 562710*(a.n:Int) - 157722*(a.t:Int) - 192162*((if a.pure then a.h else 0):Int) - 61992*((if a.pure then a.v else 0):Int) - 6888*((if a.pure then a.g else 0):Int) - 10332*((a.h*a.mt):Int) - 10332*((a.h*a.mf):Int) + 154969*((en a.n a.h):Int) + 20664*((if a.extra then a.mt else 0):Int) + 20664*((if a.extra then a.mf else 0):Int) + 30996*(a.owners:Int) - 10332*(a.visibleRoom l:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 10332 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 10332 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P23D10X1X4X1Data.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,10⟩
def ZScore (a:Atom):Int:=(122784:Int)*probe0 a+((72324:Int)*mixedUseFn a+((315444:Int)*mixedFringeFn a+(0)))
theorem sumZ (L:Ledger):L.total ZScore=(122784:Int)*L.total probe0+((72324:Int)*L.total mixedUseFn+((315444:Int)*L.total mixedFringeFn+(0))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![1820280,649740,0,0,643152],![341316,72324,0,194724,48372,0,59352,43800,109266,0,11976,0,0,0,0,0,0],10332⟩
def priceZ (a:Atom):Int:=(![1820280,649740,0,0,643152] : Fin 5→Int) a.role - 341316*(a.n:Int) - 72324*(a.t:Int) - 194724*((if a.pure then a.v else 0):Int) - 48372*((if a.pure then a.g else 0):Int) - 59352*((a.h*a.mt):Int) - 43800*((a.h*a.mf):Int) + 109266*((en a.n a.h):Int) + 11976*((ce a.t a.g):Int) + 10332*(a.owners:Int) - 30996*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 30996 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 30996 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P23D10X1X4X1Data.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D10X1X4X1L2
