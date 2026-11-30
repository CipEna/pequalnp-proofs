import PEqualNP.Research.L_meta_8101.L_meta_8101_P28ExistingSquareK6P2Q2T000D4X6X5X1Codes
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X6X5X1L0
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P28ExistingSquareK6P2Q2T000D4X6X5X1Base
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
abbrev capZ:Meter:=⟨6,1⟩
def ZScore (a:Atom):Int:=(42:Int)*probe0 a+((1:Int)*primaryTagFn a+(0))
theorem sumZ (L:Ledger):L.total ZScore=(42:Int)*L.total probe0+((1:Int)*L.total primaryTagFn+(0)):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![18,8,0,0,0],![8,10,0,0,0,0,2,0,3,0,0,0,4,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![18,8,0,0,0] : Fin 5→Int) a.role - 8*(a.n:Int) - 10*(a.t:Int) - 2*((a.h*a.mt):Int) + 3*((en a.n a.h):Int) + 4*((if a.extra then a.mt else 0):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D4X6X5X1Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X6X5X1L0
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X6X5X1L1
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P28ExistingSquareK6P2Q2T000D4X6X5X1Base
abbrev capW:Meter:=⟨5,0⟩
def WScore (a:Atom):Int:=(2508:Int)*fringeDebit1 a+((624:Int)*fringeDebit4 a+((-240:Int)*fringeRefund1 a+((-31:Int)*fringeRefund4 a+((-540:Int)*tagRefund4 a+(0)))))
theorem sumW (L:Ledger):L.total WScore=(2508:Int)*L.total fringeDebit1+((624:Int)*L.total fringeDebit4+((-240:Int)*L.total fringeRefund1+((-31:Int)*L.total fringeRefund4+((-540:Int)*L.total tagRefund4+(0))))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![52135,7536,0,0,0],![12540,2911,0,5008,0,395,2508,1252,7524,0,0,0,2508,1252,0,0,0],0⟩
def priceW (a:Atom):Int:=(![52135,7536,0,0,0] : Fin 5→Int) a.role - 12540*(a.n:Int) - 2911*(a.t:Int) - 5008*((if a.pure then a.v else 0):Int) - 395*((if a.pure then a.b else 0):Int) - 2508*((a.h*a.mt):Int) - 1252*((a.h*a.mf):Int) + 7524*((en a.n a.h):Int) + 2508*((if a.extra then a.mt else 0):Int) + 1252*((if a.extra then a.mf else 0):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D4X6X5X1Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨6,1⟩
def ZScore (a:Atom):Int:=(-18000:Int)*probe0 a+((288:Int)*primaryTagFn a+((-2508:Int)*fringeRefund1 a+((-624:Int)*fringeRefund4 a+((240:Int)*fringeDebit1 a+((31:Int)*fringeDebit4 a+((540:Int)*tagDebit4 a+(0)))))))
theorem sumZ (L:Ledger):L.total ZScore=(-18000:Int)*L.total probe0+((288:Int)*L.total primaryTagFn+((-2508:Int)*L.total fringeRefund1+((-624:Int)*L.total fringeRefund4+((240:Int)*L.total fringeDebit1+((31:Int)*L.total fringeDebit4+((540:Int)*L.total tagDebit4+(0))))))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![24048,644,0,0,0],![960,2976,0,0,0,288,192,48,288,0,0,0,144,0,0,288,0],0⟩
def priceZ (a:Atom):Int:=(![24048,644,0,0,0] : Fin 5→Int) a.role - 960*(a.n:Int) - 2976*(a.t:Int) - 288*((if a.pure then a.b else 0):Int) - 192*((a.h*a.mt):Int) - 48*((a.h*a.mf):Int) + 288*((en a.n a.h):Int) + 144*((if a.extra then a.mt else 0):Int) - 288*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D4X6X5X1Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X6X5X1L1
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X6X5X1L2
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P28ExistingSquareK6P2Q2T000D4X6X5X1Base
abbrev capW:Meter:=⟨5,4⟩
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
abbrev capZ:Meter:=⟨6,1⟩
def ZScore (a:Atom):Int:=(9:Int)*primaryTagFn a+(0)
theorem sumZ (L:Ledger):L.total ZScore=(9:Int)*L.total primaryTagFn+(0):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![60,20,0,0,0],![20,1,0,0,0,0,3,2,4,0,0,0,3,2,0,8,4],0⟩
def priceZ (a:Atom):Int:=(![60,20,0,0,0] : Fin 5→Int) a.role - 20*(a.n:Int) - 1*(a.t:Int) - 3*((a.h*a.mt):Int) - 2*((a.h*a.mf):Int) + 4*((en a.n a.h):Int) + 3*((if a.extra then a.mt else 0):Int) + 2*((if a.extra then a.mf else 0):Int) - 8*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 4*((tailCost a):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D4X6X5X1Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X6X5X1L2
