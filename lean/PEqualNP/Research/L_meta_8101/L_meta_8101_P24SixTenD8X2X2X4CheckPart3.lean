import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD8X2X2X4Codes
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD8X2X2X4L9
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD8X2X2X4Base
abbrev capW:Meter:=⟨2,8⟩
def WScore (a:Atom):Int:=(-3:Int)*fringeRefund4 a+(0)
theorem sumW (L:Ledger):L.total WScore=(-3:Int)*L.total fringeRefund4+(0):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![36,0,0,0,0],![0,12,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![36,0,0,0,0] : Fin 5→Int) a.role - 12*(a.t:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD8X2X2X4Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨2,8⟩
def ZScore (a:Atom):Int:=(19:Int)*probe0 a+((60:Int)*probe4 a+((-19:Int)*probe7 a+((17:Int)*probe8 a+((-33:Int)*probe9 a+((5:Int)*primaryTagFn a+((3:Int)*fringeDebit4 a+(0)))))))
theorem sumZ (L:Ledger):L.total ZScore=(19:Int)*L.total probe0+((60:Int)*L.total probe4+((-19:Int)*L.total probe7+((17:Int)*L.total probe8+((-33:Int)*L.total probe9+((5:Int)*L.total primaryTagFn+((3:Int)*L.total fringeDebit4+(0))))))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![135,33,0,0,0],![43,22,0,11,0,0,1,5,19,0,0,0,0,3,0,4,0],0⟩
def priceZ (a:Atom):Int:=(![135,33,0,0,0] : Fin 5→Int) a.role - 43*(a.n:Int) - 22*(a.t:Int) - 11*((if a.pure then a.v else 0):Int) - 1*((a.h*a.mt):Int) - 5*((a.h*a.mf):Int) + 19*((en a.n a.h):Int) + 3*((if a.extra then a.mf else 0):Int) - 4*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD8X2X2X4Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD8X2X2X4L9
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD8X2X2X4L10
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD8X2X2X4Base
abbrev capW:Meter:=⟨2,8⟩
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
abbrev capZ:Meter:=⟨2,8⟩
def ZScore (a:Atom):Int:=(6:Int)*probe4 a+((-6:Int)*probe7 a+((-20:Int)*probe8 a+((2:Int)*primaryFringeFn a+(0))))
theorem sumZ (L:Ledger):L.total ZScore=(6:Int)*L.total probe4+((-6:Int)*L.total probe7+((-20:Int)*L.total probe8+((2:Int)*L.total primaryFringeFn+(0)))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![47,6,0,0,0],![6,4,0,0,0,0,3,0,3,0,0,0,6,0,0,2,0],0⟩
def priceZ (a:Atom):Int:=(![47,6,0,0,0] : Fin 5→Int) a.role - 6*(a.n:Int) - 4*(a.t:Int) - 3*((a.h*a.mt):Int) + 3*((en a.n a.h):Int) + 6*((if a.extra then a.mt else 0):Int) - 2*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD8X2X2X4Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD8X2X2X4L10
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD8X2X2X4L11
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD8X2X2X4Base
abbrev capW:Meter:=⟨2,8⟩
def WScore (a:Atom):Int:=(-6:Int)*fringeRefund4 a+(0)
theorem sumW (L:Ledger):L.total WScore=(-6:Int)*L.total fringeRefund4+(0):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![72,0,0,0,0],![0,24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![72,0,0,0,0] : Fin 5→Int) a.role - 24*(a.t:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD8X2X2X4Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨2,8⟩
def ZScore (a:Atom):Int:=(-40:Int)*probe1 a+((90:Int)*probe4 a+((-102:Int)*probe5 a+((6:Int)*fringeDebit4 a+(0))))
theorem sumZ (L:Ledger):L.total ZScore=(-40:Int)*L.total probe1+((90:Int)*L.total probe4+((-102:Int)*L.total probe5+((6:Int)*L.total fringeDebit4+(0)))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![255,30,0,0,0],![10,15,0,48,0,0,2,10,10,0,0,0,0,6,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![255,30,0,0,0] : Fin 5→Int) a.role - 10*(a.n:Int) - 15*(a.t:Int) - 48*((if a.pure then a.v else 0):Int) - 2*((a.h*a.mt):Int) - 10*((a.h*a.mf):Int) + 10*((en a.n a.h):Int) + 6*((if a.extra then a.mf else 0):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD8X2X2X4Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD8X2X2X4L11
