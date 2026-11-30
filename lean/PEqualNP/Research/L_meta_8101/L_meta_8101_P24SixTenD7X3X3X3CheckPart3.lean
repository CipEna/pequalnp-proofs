import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD7X3X3X3Codes
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L9
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD7X3X3X3Base
abbrev capW:Meter:=⟨2,7⟩
def WScore (a:Atom):Int:=(-1:Int)*probe5 a+((1:Int)*tagFeeFn a+(0))
theorem sumW (L:Ledger):L.total WScore=(-1:Int)*L.total probe5+((1:Int)*L.total tagFeeFn+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![4,0,0,0,0],![0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![4,0,0,0,0] : Fin 5→Int) a.role - 2*(a.t:Int) + WScore a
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
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L9
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L10
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD7X3X3X3Base
abbrev capW:Meter:=⟨3,7⟩
def WScore (a:Atom):Int:=(-6534:Int)*probe1 a+((84:Int)*probe4 a+((7:Int)*primaryFringeFn a+((56:Int)*fringeDebit4 a+((-1782:Int)*fringeRefund1 a+((-198:Int)*fringeRefund2 a+(0))))))
theorem sumW (L:Ledger):L.total WScore=(-6534:Int)*L.total probe1+((84:Int)*L.total probe4+((7:Int)*L.total primaryFringeFn+((56:Int)*L.total fringeDebit4+((-1782:Int)*L.total fringeRefund1+((-198:Int)*L.total fringeRefund2+(0)))))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![7668,-224,0,0,0],![98,0,0,210,0,0,56,56,28,0,0,0,28,0,0,0,0],154⟩
def priceW (a:Atom):Int:=(![7668,-224,0,0,0] : Fin 5→Int) a.role - 98*(a.n:Int) - 210*((if a.pure then a.v else 0):Int) - 56*((a.h*a.mt):Int) - 56*((a.h*a.mf):Int) + 28*((en a.n a.h):Int) + 28*((if a.extra then a.mt else 0):Int) + 154*(a.owners:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD7X3X3X3Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨3,2⟩
def ZScore (a:Atom):Int:=(-85000:Int)*probe0 a+((-5148:Int)*probe2 a+((5148:Int)*probe3 a+((396:Int)*probe6 a+((6930:Int)*probe7 a+((1716:Int)*primaryFringeFn a+((7326:Int)*primaryTagFn a+((-56:Int)*fringeRefund4 a+((1782:Int)*fringeDebit1 a+((198:Int)*fringeDebit2 a+(0))))))))))
theorem sumZ (L:Ledger):L.total ZScore=(-85000:Int)*L.total probe0+((-5148:Int)*L.total probe2+((5148:Int)*L.total probe3+((396:Int)*L.total probe6+((6930:Int)*L.total probe7+((1716:Int)*L.total primaryFringeFn+((7326:Int)*L.total primaryTagFn+((-56:Int)*L.total fringeRefund4+((1782:Int)*L.total fringeDebit1+((198:Int)*L.total fringeDebit2+(0)))))))))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![238456,25740,0,0,0],![22770,22296,0,8096,13584,30764,1980,2178,5148,0,0,0,1980,2178,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![238456,25740,0,0,0] : Fin 5→Int) a.role - 22770*(a.n:Int) - 22296*(a.t:Int) - 8096*((if a.pure then a.v else 0):Int) - 13584*((if a.pure then a.g else 0):Int) - 30764*((if a.pure then a.b else 0):Int) - 1980*((a.h*a.mt):Int) - 2178*((a.h*a.mf):Int) + 5148*((en a.n a.h):Int) + 1980*((if a.extra then a.mt else 0):Int) + 2178*((if a.extra then a.mf else 0):Int) - 154*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 154 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 154 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD7X3X3X3Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L10
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L11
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
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD7X3X3X3L11
