import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD7X3X3X3Codes
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L24
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD7X3X3X3Base
abbrev capW:Meter:=⟨3,7⟩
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
abbrev capZ:Meter:=⟨3,7⟩
def ZScore (a:Atom):Int:=(-3:Int)*probe2 a+((7:Int)*probe9 a+((-54:Int)*probe11 a+(0)))
theorem sumZ (L:Ledger):L.total ZScore=(-3:Int)*L.total probe2+((7:Int)*L.total probe9+((-54:Int)*L.total probe11+(0))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![54,9,0,0,0],![6,0,0,0,0,0,6,0,3,0,0,0,16,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![54,9,0,0,0] : Fin 5→Int) a.role - 6*(a.n:Int) - 6*((a.h*a.mt):Int) + 3*((en a.n a.h):Int) + 16*((if a.extra then a.mt else 0):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD7X3X3X3Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L24
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L25
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD7X3X3X3Base
abbrev capW:Meter:=⟨3,7⟩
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
abbrev capZ:Meter:=⟨3,7⟩
def ZScore (a:Atom):Int:=(3:Int)*probe3 a+((-12:Int)*probe10 a+((3:Int)*primaryTagFn a+(0)))
theorem sumZ (L:Ledger):L.total ZScore=(3:Int)*L.total probe3+((-12:Int)*L.total probe10+((3:Int)*L.total primaryTagFn+(0))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![28,12,0,0,0],![12,0,0,0,0,0,2,0,3,0,0,0,4,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![28,12,0,0,0] : Fin 5→Int) a.role - 12*(a.n:Int) - 2*((a.h*a.mt):Int) + 3*((en a.n a.h):Int) + 4*((if a.extra then a.mt else 0):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD7X3X3X3Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L25
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L26
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD7X3X3X3Base
abbrev capW:Meter:=⟨3,7⟩
def WScore (a:Atom):Int:=(-36:Int)*probe1 a+((-6:Int)*fringeRefund2 a+(0))
theorem sumW (L:Ledger):L.total WScore=(-36:Int)*L.total probe1+((-6:Int)*L.total fringeRefund2+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![36,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![36,0,0,0,0] : Fin 5→Int) a.role + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD7X3X3X3Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨3,7⟩
def ZScore (a:Atom):Int:=(-9:Int)*probe0 a+((-30:Int)*probe2 a+((-42:Int)*probe9 a+((12:Int)*primaryTagFn a+((6:Int)*fringeDebit2 a+(0)))))
theorem sumZ (L:Ledger):L.total ZScore=(-9:Int)*L.total probe0+((-30:Int)*L.total probe2+((-42:Int)*L.total probe9+((12:Int)*L.total primaryTagFn+((6:Int)*L.total fringeDebit2+(0))))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![126,66,0,0,0],![48,7,0,0,0,0,2,4,14,0,0,0,2,4,0,19,0],0⟩
def priceZ (a:Atom):Int:=(![126,66,0,0,0] : Fin 5→Int) a.role - 48*(a.n:Int) - 7*(a.t:Int) - 2*((a.h*a.mt):Int) - 4*((a.h*a.mf):Int) + 14*((en a.n a.h):Int) + 2*((if a.extra then a.mt else 0):Int) + 4*((if a.extra then a.mf else 0):Int) - 19*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD7X3X3X3Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L26
