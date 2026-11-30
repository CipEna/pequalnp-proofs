import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD7X3X3X3Codes
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L12
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD7X3X3X3Base
abbrev capW:Meter:=⟨3,7⟩
def WScore (a:Atom):Int:=(-35:Int)*probe5 a+((35:Int)*probe8 a+((-12:Int)*fringeRefund1 a+((-4:Int)*fringeRefund2 a+((-5:Int)*fringeRefund3 a+(0)))))
theorem sumW (L:Ledger):L.total WScore=(-35:Int)*L.total probe5+((35:Int)*L.total probe8+((-12:Int)*L.total fringeRefund1+((-4:Int)*L.total fringeRefund2+((-5:Int)*L.total fringeRefund3+(0))))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![105,0,0,0,0],![0,35,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![105,0,0,0,0] : Fin 5→Int) a.role - 35*(a.t:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD7X3X3X3Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨3,7⟩
def ZScore (a:Atom):Int:=(-43:Int)*probe2 a+((32:Int)*probe3 a+((45:Int)*probe6 a+((7:Int)*primaryFringeFn a+((52:Int)*primaryTagFn a+((12:Int)*fringeDebit1 a+((4:Int)*fringeDebit2 a+((5:Int)*fringeDebit3 a+(0))))))))
theorem sumZ (L:Ledger):L.total ZScore=(-43:Int)*L.total probe2+((32:Int)*L.total probe3+((45:Int)*L.total probe6+((7:Int)*L.total primaryFringeFn+((52:Int)*L.total primaryTagFn+((12:Int)*L.total fringeDebit1+((4:Int)*L.total fringeDebit2+((5:Int)*L.total fringeDebit3+(0)))))))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![480,150,0,0,0],![142,0,0,84,0,0,16,20,29,0,0,0,16,20,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![480,150,0,0,0] : Fin 5→Int) a.role - 142*(a.n:Int) - 84*((if a.pure then a.v else 0):Int) - 16*((a.h*a.mt):Int) - 20*((a.h*a.mf):Int) + 29*((en a.n a.h):Int) + 16*((if a.extra then a.mt else 0):Int) + 20*((if a.extra then a.mf else 0):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD7X3X3X3Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L12
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L13
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD7X3X3X3Base
abbrev capW:Meter:=⟨3,7⟩
def WScore (a:Atom):Int:=(-1:Int)*probe5 a+((-2:Int)*probe8 a+((1:Int)*tagFeeFn a+(0)))
theorem sumW (L:Ledger):L.total WScore=(-1:Int)*L.total probe5+((-2:Int)*L.total probe8+((1:Int)*L.total tagFeeFn+(0))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![3,0,0,0,0],![0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![3,0,0,0,0] : Fin 5→Int) a.role - 1*(a.t:Int) + WScore a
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
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L13
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L14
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
def ZScore (a:Atom):Int:=(-30:Int)*probe2 a+((15:Int)*probe3 a+((26:Int)*probe6 a+((-80:Int)*probe7 a+((5:Int)*primaryFringeFn a+((25:Int)*primaryTagFn a+((6:Int)*fringeDebit2 a+(0)))))))
theorem sumZ (L:Ledger):L.total ZScore=(-30:Int)*L.total probe2+((15:Int)*L.total probe3+((26:Int)*L.total probe6+((-80:Int)*L.total probe7+((5:Int)*L.total primaryFringeFn+((25:Int)*L.total primaryTagFn+((6:Int)*L.total fringeDebit2+(0))))))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![360,88,0,0,0],![70,40,0,0,0,0,5,10,15,0,0,0,5,10,0,40,0],0⟩
def priceZ (a:Atom):Int:=(![360,88,0,0,0] : Fin 5→Int) a.role - 70*(a.n:Int) - 40*(a.t:Int) - 5*((a.h*a.mt):Int) - 10*((a.h*a.mf):Int) + 15*((en a.n a.h):Int) + 5*((if a.extra then a.mt else 0):Int) + 10*((if a.extra then a.mf else 0):Int) - 40*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD7X3X3X3Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L14
