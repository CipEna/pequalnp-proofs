import PEqualNP.Research.L_meta_8101.L_meta_8101_P28ExistingSquareK6P2Q2T000D4X4X5X3Codes
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X4X5X3L6
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P28ExistingSquareK6P2Q2T000D4X4X5X3Base
abbrev capW:Meter:=⟨5,0⟩
def WScore (a:Atom):Int:=(-40:Int)*probe1 a+((10:Int)*fringeDebit4 a+(0))
theorem sumW (L:Ledger):L.total WScore=(-40:Int)*L.total probe1+((10:Int)*L.total fringeDebit4+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![0,-40,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![0,-40,0,0,0] : Fin 5→Int) a.role + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D4X4X5X3Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨4,1⟩
def ZScore (a:Atom):Int:=(84:Int)*probe0 a+((21:Int)*primaryTagFn a+((-10:Int)*fringeRefund4 a+(0)))
theorem sumZ (L:Ledger):L.total ZScore=(84:Int)*L.total probe0+((21:Int)*L.total primaryTagFn+((-10:Int)*L.total fringeRefund4+(0))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![304,0,0,0,0],![84,76,0,0,24,0,0,0,21,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![304,0,0,0,0] : Fin 5→Int) a.role - 84*(a.n:Int) - 76*(a.t:Int) - 24*((if a.pure then a.g else 0):Int) + 21*((en a.n a.h):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D4X4X5X3Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X4X5X3L6
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X4X5X3L7
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P28ExistingSquareK6P2Q2T000D4X4X5X3Base
abbrev capW:Meter:=⟨5,0⟩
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
abbrev capZ:Meter:=⟨4,1⟩
def ZScore (a:Atom):Int:=(-30:Int)*probe0 a+(0)
theorem sumZ (L:Ledger):L.total ZScore=(-30:Int)*L.total probe0+(0):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![144,60,0,0,0],![30,6,0,0,3,1,9,3,18,0,0,0,15,3,0,11,3],0⟩
def priceZ (a:Atom):Int:=(![144,60,0,0,0] : Fin 5→Int) a.role - 30*(a.n:Int) - 6*(a.t:Int) - 3*((if a.pure then a.g else 0):Int) - 1*((if a.pure then a.b else 0):Int) - 9*((a.h*a.mt):Int) - 3*((a.h*a.mf):Int) + 18*((en a.n a.h):Int) + 15*((if a.extra then a.mt else 0):Int) + 3*((if a.extra then a.mf else 0):Int) - 11*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 3*((tailCost a):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D4X4X5X3Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X4X5X3L7
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X4X5X3L8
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
abbrev capZ:Meter:=⟨4,1⟩
def ZScore (a:Atom):Int:=(10:Int)*primaryTagFn a+(0)
theorem sumZ (L:Ledger):L.total ZScore=(10:Int)*L.total primaryTagFn+(0):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![52,20,0,0,0],![20,0,3,0,0,0,3,1,4,0,0,0,3,1,0,4,2],0⟩
def priceZ (a:Atom):Int:=(![52,20,0,0,0] : Fin 5→Int) a.role - 20*(a.n:Int) - 3*((if a.pure then a.h else 0):Int) - 3*((a.h*a.mt):Int) - 1*((a.h*a.mf):Int) + 4*((en a.n a.h):Int) + 3*((if a.extra then a.mt else 0):Int) + 1*((if a.extra then a.mf else 0):Int) - 4*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 2*((tailCost a):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D4X4X5X3Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X4X5X3L8
