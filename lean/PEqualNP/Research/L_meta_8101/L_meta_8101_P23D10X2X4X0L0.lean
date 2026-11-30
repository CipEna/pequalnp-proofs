import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X2X4X0Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X2X4X0Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D10X2X4X0L0
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D10X2X4X0Base
abbrev capW:Meter:=⟨4,2⟩
def WScore (a:Atom):Int:=(270:Int)*mixedUseFn a+((264:Int)*mixedFringeFn a+(0))
theorem sumW (L:Ledger):L.total WScore=(270:Int)*L.total mixedUseFn+((264:Int)*L.total mixedFringeFn+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![2160,390,0,0,570],![365,135,60,336,120,0,60,60,140,0,0,0,120,0,0,0,0],30⟩
def priceW (a:Atom):Int:=(![2160,390,0,0,570] : Fin 5→Int) a.role - 365*(a.n:Int) - 135*(a.t:Int) - 60*((if a.pure then a.h else 0):Int) - 336*((if a.pure then a.v else 0):Int) - 120*((if a.pure then a.g else 0):Int) - 60*((a.h*a.mt):Int) - 60*((a.h*a.mf):Int) + 140*((en a.n a.h):Int) + 120*((if a.extra then a.mt else 0):Int) + 30*(a.owners:Int) - 24*(a.visibleRoom l:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 24 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 24 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P23D10X2X4X0Data.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨2,2⟩
def ZScore (a:Atom):Int:=(600:Int)*probe0 a+((264:Int)*mixedUseFn a+((270:Int)*mixedFringeFn a+(0)))
theorem sumZ (L:Ledger):L.total ZScore=(600:Int)*L.total probe0+((264:Int)*L.total mixedUseFn+((270:Int)*L.total mixedFringeFn+(0))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![1380,672,0,0,996],![560,300,0,30,120,0,30,30,260,0,0,0,0,0,0,0,0],24⟩
def priceZ (a:Atom):Int:=(![1380,672,0,0,996] : Fin 5→Int) a.role - 560*(a.n:Int) - 300*(a.t:Int) - 30*((if a.pure then a.v else 0):Int) - 120*((if a.pure then a.g else 0):Int) - 30*((a.h*a.mt):Int) - 30*((a.h*a.mf):Int) + 260*((en a.n a.h):Int) + 24*(a.owners:Int) - 30*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 30 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 30 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P23D10X2X4X0Data.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D10X2X4X0L0
