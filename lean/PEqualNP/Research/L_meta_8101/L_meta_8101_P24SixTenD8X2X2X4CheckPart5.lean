import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD8X2X2X4Codes
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD8X2X2X4L15
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD8X2X2X4Base
abbrev capW:Meter:=⟨2,8⟩
def WScore (a:Atom):Int:=(5:Int)*fringeDebit2 a+((8:Int)*fringeDebit4 a+(0))
theorem sumW (L:Ledger):L.total WScore=(5:Int)*L.total fringeDebit2+((8:Int)*L.total fringeDebit4+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![270,-42,0,0,0],![24,0,0,54,0,0,12,14,6,0,0,0,5,0,0,0,0],38⟩
def priceW (a:Atom):Int:=(![270,-42,0,0,0] : Fin 5→Int) a.role - 24*(a.n:Int) - 54*((if a.pure then a.v else 0):Int) - 12*((a.h*a.mt):Int) - 14*((a.h*a.mf):Int) + 6*((en a.n a.h):Int) + 5*((if a.extra then a.mt else 0):Int) + 38*(a.owners:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD8X2X2X4Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨2,8⟩
def ZScore (a:Atom):Int:=(-548:Int)*probe0 a+((-5:Int)*fringeRefund2 a+((-8:Int)*fringeRefund4 a+(0)))
theorem sumZ (L:Ledger):L.total ZScore=(-548:Int)*L.total probe0+((-5:Int)*L.total fringeRefund2+((-8:Int)*L.total fringeRefund4+(0))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![2600,0,0,0,0],![0,456,0,0,228,0,0,0,0,0,0,0,0,0,0,76,0],0⟩
def priceZ (a:Atom):Int:=(![2600,0,0,0,0] : Fin 5→Int) a.role - 456*(a.t:Int) - 228*((if a.pure then a.g else 0):Int) - 76*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) - 38*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 38 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 38 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD8X2X2X4Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD8X2X2X4L15
