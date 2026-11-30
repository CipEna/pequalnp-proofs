import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD7X3X3X3Codes
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L27
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD7X3X3X3Base
abbrev capW:Meter:=⟨3,7⟩
def WScore (a:Atom):Int:=(-12:Int)*probe1 a+((-2:Int)*fringeRefund2 a+(0))
theorem sumW (L:Ledger):L.total WScore=(-12:Int)*L.total probe1+((-2:Int)*L.total fringeRefund2+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![12,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![12,0,0,0,0] : Fin 5→Int) a.role + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD7X3X3X3Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨3,7⟩
def ZScore (a:Atom):Int:=(-12:Int)*probe0 a+((-54:Int)*probe3 a+((2:Int)*fringeDebit2 a+((5:Int)*tagSpillFn a+(0))))
theorem sumZ (L:Ledger):L.total ZScore=(-12:Int)*L.total probe0+((-54:Int)*L.total probe3+((2:Int)*L.total fringeDebit2+((5:Int)*L.total tagSpillFn+(0)))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![99,30,0,0,0],![34,13,0,8,0,7,1,2,16,0,0,0,1,2,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![99,30,0,0,0] : Fin 5→Int) a.role - 34*(a.n:Int) - 13*(a.t:Int) - 8*((if a.pure then a.v else 0):Int) - 7*((if a.pure then a.b else 0):Int) - 1*((a.h*a.mt):Int) - 2*((a.h*a.mf):Int) + 16*((en a.n a.h):Int) + 1*((if a.extra then a.mt else 0):Int) + 2*((if a.extra then a.mf else 0):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD7X3X3X3Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L27
