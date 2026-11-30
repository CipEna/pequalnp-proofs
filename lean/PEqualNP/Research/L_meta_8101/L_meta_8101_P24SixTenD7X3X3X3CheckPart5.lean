import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD7X3X3X3Codes
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L15
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD7X3X3X3Base
abbrev capW:Meter:=⟨3,7⟩
def WScore (a:Atom):Int:=(-8:Int)*probe1 a+((-1:Int)*fringeRefund4 a+(0))
theorem sumW (L:Ledger):L.total WScore=(-8:Int)*L.total probe1+((-1:Int)*L.total fringeRefund4+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![12,0,0,0,0],![0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![12,0,0,0,0] : Fin 5→Int) a.role - 1*(a.t:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD7X3X3X3Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨3,7⟩
def ZScore (a:Atom):Int:=(-8:Int)*probe6 a+((1:Int)*fringeDebit4 a+(0))
theorem sumZ (L:Ledger):L.total ZScore=(-8:Int)*L.total probe6+((1:Int)*L.total fringeDebit4+(0)):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![0,-4,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![0,-4,0,0,0] : Fin 5→Int) a.role + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD7X3X3X3Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L15
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L16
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
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L16
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L17
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD7X3X3X3Base
abbrev capW:Meter:=⟨3,7⟩
def WScore (a:Atom):Int:=(-720:Int)*probe1 a+((-6:Int)*probe4 a+((6:Int)*primaryFringeFn a+((45:Int)*fringeDebit2 a+((-120:Int)*fringeRefund2 a+(0)))))
theorem sumW (L:Ledger):L.total WScore=(-720:Int)*L.total probe1+((-6:Int)*L.total probe4+((6:Int)*L.total primaryFringeFn+((45:Int)*L.total fringeDebit2+((-120:Int)*L.total fringeRefund2+(0))))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![1302,-90,0,0,0],![50,0,0,116,0,0,26,30,12,0,0,0,11,0,0,0,0],80⟩
def priceW (a:Atom):Int:=(![1302,-90,0,0,0] : Fin 5→Int) a.role - 50*(a.n:Int) - 116*((if a.pure then a.v else 0):Int) - 26*((a.h*a.mt):Int) - 30*((a.h*a.mf):Int) + 12*((en a.n a.h):Int) + 11*((if a.extra then a.mt else 0):Int) + 80*(a.owners:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD7X3X3X3Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨3,2⟩
def ZScore (a:Atom):Int:=(-7080:Int)*probe0 a+((448:Int)*probe10 a+((1024:Int)*probe12 a+((3696:Int)*probe13 a+((240:Int)*primaryTagFn a+((-45:Int)*fringeRefund2 a+((120:Int)*fringeDebit2 a+(0)))))))
theorem sumZ (L:Ledger):L.total ZScore=(-7080:Int)*L.total probe0+((448:Int)*L.total probe10+((1024:Int)*L.total probe12+((3696:Int)*L.total probe13+((240:Int)*L.total primaryTagFn+((-45:Int)*L.total fringeRefund2+((120:Int)*L.total fringeDebit2+(0))))))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![27368,0,0,0,0],![240,2560,0,640,2560,2560,512,240,0,0,0,0,904,240,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![27368,0,0,0,0] : Fin 5→Int) a.role - 240*(a.n:Int) - 2560*(a.t:Int) - 640*((if a.pure then a.v else 0):Int) - 2560*((if a.pure then a.g else 0):Int) - 2560*((if a.pure then a.b else 0):Int) - 512*((a.h*a.mt):Int) - 240*((a.h*a.mf):Int) + 904*((if a.extra then a.mt else 0):Int) + 240*((if a.extra then a.mf else 0):Int) - 80*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 80 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 80 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD7X3X3X3Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L17
