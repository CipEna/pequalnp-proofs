import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D10X2X2X2Codes
namespace Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D10X2X2X2L6
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P27SevenTenT001D10X2X2X2Base
abbrev capW:Meter:=⟨2,10⟩
def WScore (a:Atom):Int:=(-14:Int)*probe2 a+((-1:Int)*tagRefund2 a+(0))
theorem sumW (L:Ledger):L.total WScore=(-14:Int)*L.total probe2+((-1:Int)*L.total tagRefund2+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![14,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![14,0,0,0,0] : Fin 5→Int) a.role + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P27SevenTenT001D10X2X2X2Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨2,10⟩
def ZScore (a:Atom):Int:=(-13:Int)*probe0 a+((1:Int)*tagDebit2 a+(0))
theorem sumZ (L:Ledger):L.total ZScore=(-13:Int)*L.total probe0+((1:Int)*L.total tagDebit2+(0)):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![16,0,0,0,0],![0,2,0,0,1,3,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![16,0,0,0,0] : Fin 5→Int) a.role - 2*(a.t:Int) - 1*((if a.pure then a.g else 0):Int) - 3*((if a.pure then a.b else 0):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P27SevenTenT001D10X2X2X2Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D10X2X2X2L6
