import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD6X4X5X1Codes
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD6X4X5X1L3
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD6X4X5X1Base
abbrev capW:Meter:=⟨5,6⟩
def WScore (a:Atom):Int:=0
theorem sumW (L:Ledger):L.total WScore=0:=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![0,0,0,0,0] : Fin 5→Int) a.role + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  simp only [priceW,WScore,add_zero];exact (by decide : ∀r:Fin 5,0≤(![0,0,0,0,0]:Fin 5→Int) r) a.role
abbrev capZ:Meter:=⟨4,6⟩
def ZScore (a:Atom):Int:=(230:Int)*primaryTagFn a+((90:Int)*tagSpillFn a+(0))
theorem sumZ (L:Ledger):L.total ZScore=(230:Int)*L.total primaryTagFn+((90:Int)*L.total tagSpillFn+(0)):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![4996,1382,0,0,0],![1382,231,0,0,6,0,215,147,396,0,0,0,405,269,0,588,25],0⟩
def priceZ (a:Atom):Int:=(![4996,1382,0,0,0] : Fin 5→Int) a.role - 1382*(a.n:Int) - 231*(a.t:Int) - 6*((if a.pure then a.g else 0):Int) - 215*((a.h*a.mt):Int) - 147*((a.h*a.mf):Int) + 396*((en a.n a.h):Int) + 405*((if a.extra then a.mt else 0):Int) + 269*((if a.extra then a.mf else 0):Int) - 588*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 25*((tailCost a):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD6X4X5X1Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD6X4X5X1L3
