import PEqualNP.Research.L_meta_8101.L_meta_8101_P28ExistingSquareK6P2Q2T000D4X4X5X3Codes
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X4X5X3L3
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P28ExistingSquareK6P2Q2T000D4X4X5X3Base
abbrev capW:Meter:=⟨5,0⟩
def WScore (a:Atom):Int:=(424:Int)*probe3 a+((-800:Int)*probe4 a+((24:Int)*fringeFeeFn a+((-64:Int)*fringeRefund2 a+((-24:Int)*fringeRefund4 a+(0)))))
theorem sumW (L:Ledger):L.total WScore=(424:Int)*L.total probe3+((-800:Int)*L.total probe4+((24:Int)*L.total fringeFeeFn+((-64:Int)*L.total fringeRefund2+((-24:Int)*L.total fringeRefund4+(0))))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![1696,0,0,0,0],![0,424,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![1696,0,0,0,0] : Fin 5→Int) a.role - 424*(a.t:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D4X4X5X3Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨4,1⟩
def ZScore (a:Atom):Int:=(224:Int)*probe0 a+((235:Int)*primaryTagFn a+((64:Int)*fringeDebit2 a+((24:Int)*fringeDebit4 a+(0))))
theorem sumZ (L:Ledger):L.total ZScore=(224:Int)*L.total probe0+((235:Int)*L.total primaryTagFn+((64:Int)*L.total fringeDebit2+((24:Int)*L.total fringeDebit4+(0)))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![2104,168,0,0,0],![616,174,0,0,98,0,64,56,137,0,0,0,64,56,0,224,0],0⟩
def priceZ (a:Atom):Int:=(![2104,168,0,0,0] : Fin 5→Int) a.role - 616*(a.n:Int) - 174*(a.t:Int) - 98*((if a.pure then a.g else 0):Int) - 64*((a.h*a.mt):Int) - 56*((a.h*a.mf):Int) + 137*((en a.n a.h):Int) + 64*((if a.extra then a.mt else 0):Int) + 56*((if a.extra then a.mf else 0):Int) - 224*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D4X4X5X3Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X4X5X3L3
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X4X5X3L4
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P28ExistingSquareK6P2Q2T000D4X4X5X3Base
abbrev capW:Meter:=⟨5,0⟩
def WScore (a:Atom):Int:=(6:Int)*probe2 a+((-8:Int)*probe3 a+((1:Int)*primaryTagFn a+(0)))
theorem sumW (L:Ledger):L.total WScore=(6:Int)*L.total probe2+((-8:Int)*L.total probe3+((1:Int)*L.total primaryTagFn+(0))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![18,8,0,0,0],![8,0,0,0,0,0,2,0,3,0,0,0,4,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![18,8,0,0,0] : Fin 5→Int) a.role - 8*(a.n:Int) - 2*((a.h*a.mt):Int) + 3*((en a.n a.h):Int) + 4*((if a.extra then a.mt else 0):Int) + WScore a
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
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X4X5X3L4
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X4X5X3L5
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P28ExistingSquareK6P2Q2T000D4X4X5X3Base
abbrev capW:Meter:=⟨5,0⟩
def WScore (a:Atom):Int:=(245820:Int)*probe1 a+((-173400:Int)*probe2 a+((89880:Int)*primaryFringeFn a+((10645:Int)*primaryTagFn a+((10800:Int)*fringeDebit2 a+((-1980:Int)*fringeRefund2 a+((-2860:Int)*fringeRefund4 a+(0)))))))
theorem sumW (L:Ledger):L.total WScore=(245820:Int)*L.total probe1+((-173400:Int)*L.total probe2+((89880:Int)*L.total primaryFringeFn+((10645:Int)*L.total primaryTagFn+((10800:Int)*L.total fringeDebit2+((-1980:Int)*L.total fringeRefund2+((-2860:Int)*L.total fringeRefund4+(0))))))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![743200,127680,0,0,0],![149280,20960,0,146100,0,0,10800,29220,78605,0,0,2860,10800,29220,0,0,0],0⟩
def priceW (a:Atom):Int:=(![743200,127680,0,0,0] : Fin 5→Int) a.role - 149280*(a.n:Int) - 20960*(a.t:Int) - 146100*((if a.pure then a.v else 0):Int) - 10800*((a.h*a.mt):Int) - 29220*((a.h*a.mf):Int) + 78605*((en a.n a.h):Int) + 2860*((a.t*a.b):Int) + 10800*((if a.extra then a.mt else 0):Int) + 29220*((if a.extra then a.mf else 0):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D4X4X5X3Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨4,1⟩
def ZScore (a:Atom):Int:=(59144:Int)*probe0 a+((-10800:Int)*fringeRefund2 a+((1980:Int)*fringeDebit2 a+((2860:Int)*fringeDebit4 a+(0))))
theorem sumZ (L:Ledger):L.total ZScore=(59144:Int)*L.total probe0+((-10800:Int)*L.total fringeRefund2+((1980:Int)*L.total fringeDebit2+((2860:Int)*L.total fringeDebit4+(0)))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![236624,0,0,0,0],![74544,42876,0,0,16824,0,1980,3080,39252,0,0,0,1980,3080,0,12320,0],0⟩
def priceZ (a:Atom):Int:=(![236624,0,0,0,0] : Fin 5→Int) a.role - 74544*(a.n:Int) - 42876*(a.t:Int) - 16824*((if a.pure then a.g else 0):Int) - 1980*((a.h*a.mt):Int) - 3080*((a.h*a.mf):Int) + 39252*((en a.n a.h):Int) + 1980*((if a.extra then a.mt else 0):Int) + 3080*((if a.extra then a.mf else 0):Int) - 12320*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D4X4X5X3Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X4X5X3L5
