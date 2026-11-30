import PEqualNP.Research.L_meta_8101.L_meta_8101_P28ExistingSquareK6P2Q2T000D5X4X6X1Codes
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D5X4X6X1L0
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P28ExistingSquareK6P2Q2T000D5X4X6X1Base
abbrev capW:Meter:=⟨6,5⟩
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
abbrev capZ:Meter:=⟨3,5⟩
def ZScore (a:Atom):Int:=0
theorem sumZ (L:Ledger):L.total ZScore=0:=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![16,0,0,0,0],![0,4,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![16,0,0,0,0] : Fin 5→Int) a.role - 4*(a.t:Int) - 3*((if a.pure then a.b else 0):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D5X4X6X1Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D5X4X6X1L0
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D5X4X6X1L1
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P28ExistingSquareK6P2Q2T000D5X4X6X1Base
abbrev capW:Meter:=⟨6,5⟩
def WScore (a:Atom):Int:=(42:Int)*probe0 a+((1:Int)*primaryTagFn a+(0))
theorem sumW (L:Ledger):L.total WScore=(42:Int)*L.total probe0+((1:Int)*L.total primaryTagFn+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![18,8,0,0,0],![8,10,0,0,0,0,2,0,3,0,0,0,4,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![18,8,0,0,0] : Fin 5→Int) a.role - 8*(a.n:Int) - 10*(a.t:Int) - 2*((a.h*a.mt):Int) + 3*((en a.n a.h):Int) + 4*((if a.extra then a.mt else 0):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D5X4X6X1Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨4,2⟩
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
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D5X4X6X1L1
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D5X4X6X1L2
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P28ExistingSquareK6P2Q2T000D5X4X6X1Base
abbrev capW:Meter:=⟨6,5⟩
def WScore (a:Atom):Int:=(-18:Int)*probe0 a+((5:Int)*fringeFeeFn a+((-1:Int)*fringeRefund4 a+(0)))
theorem sumW (L:Ledger):L.total WScore=(-18:Int)*L.total probe0+((5:Int)*L.total fringeFeeFn+((-1:Int)*L.total fringeRefund4+(0))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![24,0,0,0,0],![0,1,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![24,0,0,0,0] : Fin 5→Int) a.role - 1*(a.t:Int) - 2*((if a.pure then a.b else 0):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D5X4X6X1Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨4,2⟩
def ZScore (a:Atom):Int:=(1:Int)*fringeDebit4 a+(0)
theorem sumZ (L:Ledger):L.total ZScore=(1:Int)*L.total fringeDebit4+(0):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![0,-4,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![0,-4,0,0,0] : Fin 5→Int) a.role + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D5X4X6X1Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D5X4X6X1L2
