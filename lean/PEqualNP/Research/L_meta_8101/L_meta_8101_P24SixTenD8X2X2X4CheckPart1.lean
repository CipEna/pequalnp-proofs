import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD8X2X2X4Codes
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD8X2X2X4L3
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD8X2X2X4Base
abbrev capW:Meter:=⟨1,8⟩
def WScore (a:Atom):Int:=(1:Int)*tagFeeFn a+(0)
theorem sumW (L:Ledger):L.total WScore=(1:Int)*L.total tagFeeFn+(0):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![3,0,0,0,0],![0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![3,0,0,0,0] : Fin 5→Int) a.role - 2*(a.t:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD8X2X2X4Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨2,8⟩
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
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD8X2X2X4L3
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD8X2X2X4L4
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD8X2X2X4Base
abbrev capW:Meter:=⟨2,2⟩
def WScore (a:Atom):Int:=(2:Int)*tagFeeFn a+(0)
theorem sumW (L:Ledger):L.total WScore=(2:Int)*L.total tagFeeFn+(0):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![13,0,0,0,0],![0,5,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![13,0,0,0,0] : Fin 5→Int) a.role - 5*(a.t:Int) - 2*((if a.pure then a.g else 0):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD8X2X2X4Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨2,8⟩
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
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD8X2X2X4L4
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD8X2X2X4L5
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
def ZScore (a:Atom):Int:=(12:Int)*probe0 a+((127:Int)*probe4 a+((115:Int)*probe6 a+((7:Int)*primaryFringeFn a+((4:Int)*primaryTagFn a+((22:Int)*threshold2 a+(0))))))
theorem sumZ (L:Ledger):L.total ZScore=(12:Int)*L.total probe0+((127:Int)*L.total probe4+((115:Int)*L.total probe6+((7:Int)*L.total primaryFringeFn+((4:Int)*L.total primaryTagFn+((22:Int)*L.total threshold2+(0)))))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![586,118,0,0,0],![103,66,0,52,22,0,20,15,33,0,0,0,40,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![586,118,0,0,0] : Fin 5→Int) a.role - 103*(a.n:Int) - 66*(a.t:Int) - 52*((if a.pure then a.v else 0):Int) - 22*((if a.pure then a.g else 0):Int) - 20*((a.h*a.mt):Int) - 15*((a.h*a.mf):Int) + 33*((en a.n a.h):Int) + 40*((if a.extra then a.mt else 0):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD8X2X2X4Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD8X2X2X4L5
