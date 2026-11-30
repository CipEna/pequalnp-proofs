import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD8X2X2X4Codes
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD8X2X2X4L0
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
def ZScore (a:Atom):Int:=(2:Int)*probe0 a+((6:Int)*probe1 a+((2:Int)*threshold2 a+(0)))
theorem sumZ (L:Ledger):L.total ZScore=(2:Int)*L.total probe0+((6:Int)*L.total probe1+((2:Int)*L.total threshold2+(0))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![22,0,0,0,0],![6,6,0,1,2,0,0,0,1,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![22,0,0,0,0] : Fin 5→Int) a.role - 6*(a.n:Int) - 6*(a.t:Int) - 1*((if a.pure then a.v else 0):Int) - 2*((if a.pure then a.g else 0):Int) + 1*((en a.n a.h):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD8X2X2X4Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD8X2X2X4L0
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD8X2X2X4L1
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
abbrev capZ:Meter:=⟨1,8⟩
def ZScore (a:Atom):Int:=(48:Int)*probe0 a+((192:Int)*probe4 a+((6:Int)*fringeDebit4 a+(0)))
theorem sumZ (L:Ledger):L.total ZScore=(48:Int)*L.total probe0+((192:Int)*L.total probe4+((6:Int)*L.total fringeDebit4+(0))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![554,0,0,0,0],![16,110,0,0,0,0,2,16,8,0,0,0,0,24,0,79,0],0⟩
def priceZ (a:Atom):Int:=(![554,0,0,0,0] : Fin 5→Int) a.role - 16*(a.n:Int) - 110*(a.t:Int) - 2*((a.h*a.mt):Int) - 16*((a.h*a.mf):Int) + 8*((en a.n a.h):Int) + 24*((if a.extra then a.mf else 0):Int) - 79*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD8X2X2X4Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD8X2X2X4L1
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD8X2X2X4L2
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD8X2X2X4Base
abbrev capW:Meter:=⟨2,8⟩
def WScore (a:Atom):Int:=(-2:Int)*fringeRefund4 a+(0)
theorem sumW (L:Ledger):L.total WScore=(-2:Int)*L.total fringeRefund4+(0):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![24,0,0,0,0],![0,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![24,0,0,0,0] : Fin 5→Int) a.role - 8*(a.t:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD8X2X2X4Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨2,2⟩
def ZScore (a:Atom):Int:=(16:Int)*probe0 a+((-12:Int)*probe1 a+((26:Int)*probe4 a+((2:Int)*fringeDebit4 a+((5:Int)*threshold2 a+(0)))))
theorem sumZ (L:Ledger):L.total ZScore=(16:Int)*L.total probe0+((-12:Int)*L.total probe1+((26:Int)*L.total probe4+((2:Int)*L.total fringeDebit4+((5:Int)*L.total threshold2+(0))))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![277,22,0,0,0],![18,59,0,0,23,0,2,4,6,0,0,0,2,4,0,16,0],0⟩
def priceZ (a:Atom):Int:=(![277,22,0,0,0] : Fin 5→Int) a.role - 18*(a.n:Int) - 59*(a.t:Int) - 23*((if a.pure then a.g else 0):Int) - 2*((a.h*a.mt):Int) - 4*((a.h*a.mf):Int) + 6*((en a.n a.h):Int) + 2*((if a.extra then a.mt else 0):Int) + 4*((if a.extra then a.mf else 0):Int) - 16*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD8X2X2X4Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD8X2X2X4L2
