import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X1X4X1Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X1X4X1Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D10X1X4X1L1
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D10X1X4X1Base
abbrev capW:Meter:=⟨3,2⟩
def WScore (a:Atom):Int:=(-1272:Int)*probe1 a+((2438:Int)*probe2 a+((3180:Int)*mixedUseFn a+(0)))
theorem sumW (L:Ledger):L.total WScore=(-1272:Int)*L.total probe1+((2438:Int)*L.total probe2+((3180:Int)*L.total mixedUseFn+(0))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![14416,0,0,0,4134],![3074,1590,742,848,848,0,212,212,1219,0,0,0,424,424,0,0,0],636⟩
def priceW (a:Atom):Int:=(![14416,0,0,0,4134] : Fin 5→Int) a.role - 3074*(a.n:Int) - 1590*(a.t:Int) - 742*((if a.pure then a.h else 0):Int) - 848*((if a.pure then a.v else 0):Int) - 848*((if a.pure then a.g else 0):Int) - 212*((a.h*a.mt):Int) - 212*((a.h*a.mf):Int) + 1219*((en a.n a.h):Int) + 424*((if a.extra then a.mt else 0):Int) + 424*((if a.extra then a.mf else 0):Int) + 636*(a.owners:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P23D10X1X4X1Data.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,2⟩
def ZScore (a:Atom):Int:=(2824:Int)*probe0 a+((3180:Int)*mixedFringeFn a+(0))
theorem sumZ (L:Ledger):L.total ZScore=(2824:Int)*L.total probe0+((3180:Int)*L.total mixedFringeFn+(0)):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![49592,18340,0,0,22356],![10276,3316,0,6520,1272,0,1312,1308,3726,408,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![49592,18340,0,0,22356] : Fin 5→Int) a.role - 10276*(a.n:Int) - 3316*(a.t:Int) - 6520*((if a.pure then a.v else 0):Int) - 1272*((if a.pure then a.g else 0):Int) - 1312*((a.h*a.mt):Int) - 1308*((a.h*a.mf):Int) + 3726*((en a.n a.h):Int) + 408*((a.n*a.v):Int) - 636*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 636 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 636 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P23D10X1X4X1Data.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D10X1X4X1L1
