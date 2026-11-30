import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X1X5X0Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D10X1X5X0L0
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D10X1X5X0Base
abbrev capW:Meter:=⟨5,10⟩
def WScore (a:Atom):Int:=(1100:Int)*mixedUseFn a+(0)
theorem sumW (L:Ledger):L.total WScore=(1100:Int)*L.total mixedUseFn+(0):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![14850,3190,0,0,4950],![2970,550,220,3520,0,0,550,550,1045,0,0,0,1100,0,0,1100,110],330⟩
def priceW (a:Atom):Int:=(![14850,3190,0,0,4950] : Fin 5→Int) a.role - 2970*(a.n:Int) - 550*(a.t:Int) - 220*((if a.pure then a.h else 0):Int) - 3520*((if a.pure then a.v else 0):Int) - 550*((a.h*a.mt):Int) - 550*((a.h*a.mf):Int) + 1045*((en a.n a.h):Int) + 1100*((if a.extra then a.mt else 0):Int) - 1100*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 110*((tailCost a):Int) + 330*(a.owners:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (scanRowsSound (m:=l) (pay:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,10⟩
def ZScore (a:Atom):Int:=(1100:Int)*mixedFringeFn a+(0)
theorem sumZ (L:Ledger):L.total ZScore=(1100:Int)*L.total mixedFringeFn+(0):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![17958,5244,0,0,6240],![3248,498,0,2328,0,0,624,540,1250,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![17958,5244,0,0,6240] : Fin 5→Int) a.role - 3248*(a.n:Int) - 498*(a.t:Int) - 2328*((if a.pure then a.v else 0):Int) - 624*((a.h*a.mt):Int) - 540*((a.h*a.mf):Int) + 1250*((en a.n a.h):Int) - 330*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 330 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 330 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (scanRowsSound (m:=r) (pay:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D10X1X5X0L0
