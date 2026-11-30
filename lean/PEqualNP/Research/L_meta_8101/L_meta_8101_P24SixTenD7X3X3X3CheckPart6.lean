import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD7X3X3X3Codes
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L18
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD7X3X3X3Base
abbrev capW:Meter:=⟨3,2⟩
def WScore (a:Atom):Int:=(-1:Int)*probe1 a+((2:Int)*probe8 a+(0))
theorem sumW (L:Ledger):L.total WScore=(-1:Int)*L.total probe1+((2:Int)*L.total probe8+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![4,0,0,0,0],![0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![4,0,0,0,0] : Fin 5→Int) a.role - 1*(a.t:Int) - 1*((if a.pure then a.g else 0):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD7X3X3X3Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨3,7⟩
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
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L18
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L19
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD7X3X3X3Base
abbrev capW:Meter:=⟨3,7⟩
def WScore (a:Atom):Int:=(-21:Int)*probe1 a+((-3:Int)*fringeRefund1 a+((-2:Int)*fringeRefund2 a+(0)))
theorem sumW (L:Ledger):L.total WScore=(-21:Int)*L.total probe1+((-3:Int)*L.total fringeRefund1+((-2:Int)*L.total fringeRefund2+(0))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![21,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![21,0,0,0,0] : Fin 5→Int) a.role + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD7X3X3X3Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨3,7⟩
def ZScore (a:Atom):Int:=(12:Int)*probe12 a+((76:Int)*probe13 a+((21:Int)*primaryTagFn a+((3:Int)*fringeDebit1 a+((2:Int)*fringeDebit2 a+(0)))))
theorem sumZ (L:Ledger):L.total ZScore=(12:Int)*L.total probe12+((76:Int)*L.total probe13+((21:Int)*L.total primaryTagFn+((3:Int)*L.total fringeDebit1+((2:Int)*L.total fringeDebit2+(0))))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![186,28,0,0,0],![35,0,0,0,0,0,6,8,1,0,0,0,6,8,0,33,1],0⟩
def priceZ (a:Atom):Int:=(![186,28,0,0,0] : Fin 5→Int) a.role - 35*(a.n:Int) - 6*((a.h*a.mt):Int) - 8*((a.h*a.mf):Int) + 1*((en a.n a.h):Int) + 6*((if a.extra then a.mt else 0):Int) + 8*((if a.extra then a.mf else 0):Int) - 33*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 1*((tailCost a):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD7X3X3X3Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L19
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L20
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD7X3X3X3Base
abbrev capW:Meter:=⟨3,7⟩
def WScore (a:Atom):Int:=(-3:Int)*probe1 a+((-3:Int)*probe8 a+((2:Int)*tagFeeFn a+(0)))
theorem sumW (L:Ledger):L.total WScore=(-3:Int)*L.total probe1+((-3:Int)*L.total probe8+((2:Int)*L.total tagFeeFn+(0))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![9,0,0,0,0],![0,2,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![9,0,0,0,0] : Fin 5→Int) a.role - 2*(a.t:Int) - 1*((if a.pure then a.g else 0):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD7X3X3X3Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨3,7⟩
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
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L20
