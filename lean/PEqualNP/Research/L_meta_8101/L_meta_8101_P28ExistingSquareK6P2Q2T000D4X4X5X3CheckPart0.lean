import PEqualNP.Research.L_meta_8101.L_meta_8101_P28ExistingSquareK6P2Q2T000D4X4X5X3Codes
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X4X5X3L0
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P28ExistingSquareK6P2Q2T000D4X4X5X3Base
abbrev capW:Meter:=⟨5,1⟩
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
abbrev capZ:Meter:=⟨3,1⟩
def ZScore (a:Atom):Int:=0
theorem sumZ (L:Ledger):L.total ZScore=0:=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![10,0,0,0,0],![0,3,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![10,0,0,0,0] : Fin 5→Int) a.role - 3*(a.t:Int) - 1*((if a.pure then a.g else 0):Int) - 1*((if a.pure then a.b else 0):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D4X4X5X3Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X4X5X3L0
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X4X5X3L1
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P28ExistingSquareK6P2Q2T000D4X4X5X3Base
abbrev capW:Meter:=⟨3,1⟩
def WScore (a:Atom):Int:=(-81:Int)*fringeRefund2 a+((-134:Int)*fringeRefund4 a+(0))
theorem sumW (L:Ledger):L.total WScore=(-81:Int)*L.total fringeRefund2+((-134:Int)*L.total fringeRefund4+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![3596,0,0,0,0],![0,1154,0,0,134,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![3596,0,0,0,0] : Fin 5→Int) a.role - 1154*(a.t:Int) - 134*((if a.pure then a.g else 0):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D4X4X5X3Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨4,1⟩
def ZScore (a:Atom):Int:=(81:Int)*fringeDebit2 a+((134:Int)*fringeDebit4 a+(0))
theorem sumZ (L:Ledger):L.total ZScore=(81:Int)*L.total fringeDebit2+((134:Int)*L.total fringeDebit4+(0)):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![6736,872,0,0,0],![1570,324,0,712,162,0,324,178,874,0,0,0,559,178,0,0,8],0⟩
def priceZ (a:Atom):Int:=(![6736,872,0,0,0] : Fin 5→Int) a.role - 1570*(a.n:Int) - 324*(a.t:Int) - 712*((if a.pure then a.v else 0):Int) - 162*((if a.pure then a.g else 0):Int) - 324*((a.h*a.mt):Int) - 178*((a.h*a.mf):Int) + 874*((en a.n a.h):Int) + 559*((if a.extra then a.mt else 0):Int) + 178*((if a.extra then a.mf else 0):Int) + 8*((tailCost a):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D4X4X5X3Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X4X5X3L1
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X4X5X3L2
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P28ExistingSquareK6P2Q2T000D4X4X5X3Base
abbrev capW:Meter:=⟨5,0⟩
def WScore (a:Atom):Int:=(2:Int)*probe3 a+((4:Int)*probe4 a+(0))
theorem sumW (L:Ledger):L.total WScore=(2:Int)*L.total probe3+((4:Int)*L.total probe4+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![0,0,0,0,0],![0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![0,0,0,0,0] : Fin 5→Int) a.role - 1*((if a.pure then a.g else 0):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D4X4X5X3Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨4,1⟩
def ZScore (a:Atom):Int:=0
theorem sumZ (L:Ledger):L.total ZScore=0:=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![0,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![0,0,0,0,0] : Fin 5→Int) a.role + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  simp only [priceZ,ZScore,add_zero];exact (by decide : ∀r:Fin 5,0≤(![0,0,0,0,0]:Fin 5→Int) r) a.role
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X4X5X3L2
