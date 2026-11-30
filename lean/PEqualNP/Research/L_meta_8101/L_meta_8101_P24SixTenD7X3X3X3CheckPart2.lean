import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD7X3X3X3Codes
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L6
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD7X3X3X3Base
abbrev capW:Meter:=⟨3,7⟩
def WScore (a:Atom):Int:=(5:Int)*probe5 a+(0)
theorem sumW (L:Ledger):L.total WScore=(5:Int)*L.total probe5+(0):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![1,0,0,0,0],![0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![1,0,0,0,0] : Fin 5→Int) a.role - 1*((if a.pure then a.g else 0):Int) + WScore a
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
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L6
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L7
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD7X3X3X3Base
abbrev capW:Meter:=⟨1,7⟩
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
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L7
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L8
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD7X3X3X3Base
abbrev capW:Meter:=⟨2,7⟩
def WScore (a:Atom):Int:=(-1:Int)*tagRefund2 a+(0)
theorem sumW (L:Ledger):L.total WScore=(-1:Int)*L.total tagRefund2+(0):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![15,0,0,0,0],![0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![15,0,0,0,0] : Fin 5→Int) a.role - 5*(a.t:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD7X3X3X3Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨3,2⟩
def ZScore (a:Atom):Int:=(-18:Int)*probe0 a+((1:Int)*tagDebit2 a+(0))
theorem sumZ (L:Ledger):L.total ZScore=(-18:Int)*L.total probe0+((1:Int)*L.total tagDebit2+(0)):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![28,0,0,0,0],![0,4,0,0,2,4,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![28,0,0,0,0] : Fin 5→Int) a.role - 4*(a.t:Int) - 2*((if a.pure then a.g else 0):Int) - 4*((if a.pure then a.b else 0):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD7X3X3X3Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L8
