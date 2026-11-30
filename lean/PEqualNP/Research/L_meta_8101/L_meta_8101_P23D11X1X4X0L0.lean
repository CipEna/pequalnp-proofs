import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X4X0Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D11X1X4X0L0
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D11X1X4X0Base
abbrev capW:Meter:=⟨4,11⟩
def WScore (a:Atom):Int:=(4180:Int)*probe0 a+((640:Int)*mixedUseFn a+(0))
theorem sumW (L:Ledger):L.total WScore=(4180:Int)*L.total probe0+((640:Int)*L.total mixedUseFn+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![29070,6840,0,0,10240],![5940,640,0,7059,270,0,1280,1280,2420,0,0,0,2560,0,0,0,0],100⟩
def priceW (a:Atom):Int:=(![29070,6840,0,0,10240] : Fin 5→Int) a.role - 5940*(a.n:Int) - 640*(a.t:Int) - 7059*((if a.pure then a.v else 0):Int) - 270*((if a.pure then a.g else 0):Int) - 1280*((a.h*a.mt):Int) - 1280*((a.h*a.mf):Int) + 2420*((en a.n a.h):Int) + 2560*((if a.extra then a.mt else 0):Int) + 100*(a.owners:Int) - 81*(a.visibleRoom l:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 81 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 81 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (scanRowsSound (m:=l) (pay:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,11⟩
def ZScore (a:Atom):Int:=(640:Int)*mixedFringeFn a+(0)
theorem sumZ (L:Ledger):L.total ZScore=(640:Int)*L.total mixedFringeFn+(0):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![2015,288,0,0,630],![240,65,0,225,0,0,65,65,80,0,0,0,0,0,0,0,0],81⟩
def priceZ (a:Atom):Int:=(![2015,288,0,0,630] : Fin 5→Int) a.role - 240*(a.n:Int) - 65*(a.t:Int) - 225*((if a.pure then a.v else 0):Int) - 65*((a.h*a.mt):Int) - 65*((a.h*a.mf):Int) + 80*((en a.n a.h):Int) + 81*(a.owners:Int) - 100*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 100 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 100 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (scanRowsSound (m:=r) (pay:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D11X1X4X0L0
