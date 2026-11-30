import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D9X3X2X2Codes
namespace Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D9X3X2X2L0
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P27SevenTenT001D9X3X2X2Base
abbrev capW:Meter:=⟨2,2⟩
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
abbrev capZ:Meter:=⟨3,9⟩
def ZScore (a:Atom):Int:=(48:Int)*probe0 a+(0)
theorem sumZ (L:Ledger):L.total ZScore=(48:Int)*L.total probe0+(0):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![180,42,0,0,60],![41,0,0,24,0,0,9,6,20,0,0,0,18,12,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![180,42,0,0,60] : Fin 5→Int) a.role - 41*(a.n:Int) - 24*((if a.pure then a.v else 0):Int) - 9*((a.h*a.mt):Int) - 6*((a.h*a.mf):Int) + 20*((en a.n a.h):Int) + 18*((if a.extra then a.mt else 0):Int) + 12*((if a.extra then a.mf else 0):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P27SevenTenT001D9X3X2X2Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D9X3X2X2L0
namespace Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D9X3X2X2L1
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P27SevenTenT001D9X3X2X2Base
abbrev capW:Meter:=⟨2,2⟩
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
abbrev capZ:Meter:=⟨3,9⟩
def ZScore (a:Atom):Int:=(-6:Int)*probe0 a+((9:Int)*probe1 a+(0))
theorem sumZ (L:Ledger):L.total ZScore=(-6:Int)*L.total probe0+((9:Int)*L.total probe1+(0)):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![12,6,0,0,6],![5,0,3,0,0,0,0,0,2,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![12,6,0,0,6] : Fin 5→Int) a.role - 5*(a.n:Int) - 3*((if a.pure then a.h else 0):Int) + 2*((en a.n a.h):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P27SevenTenT001D9X3X2X2Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D9X3X2X2L1
namespace Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D9X3X2X2L2
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P27SevenTenT001D9X3X2X2Base
abbrev capW:Meter:=⟨2,2⟩
def WScore (a:Atom):Int:=(1944:Int)*mixedUseFn a+((728:Int)*mixedFringeFn a+((480:Int)*fringeDebit1 a+((360:Int)*fringeDebit2 a+((-184:Int)*fringeRefund4 a+(0)))))
theorem sumW (L:Ledger):L.total WScore=(1944:Int)*L.total mixedUseFn+((728:Int)*L.total mixedFringeFn+((480:Int)*L.total fringeDebit1+((360:Int)*L.total fringeDebit2+((-184:Int)*L.total fringeRefund4+(0))))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![8800,-880,0,0,1680],![448,800,0,786,560,0,280,240,160,0,0,0,80,0,0,0,0],368⟩
def priceW (a:Atom):Int:=(![8800,-880,0,0,1680] : Fin 5→Int) a.role - 448*(a.n:Int) - 800*(a.t:Int) - 786*((if a.pure then a.v else 0):Int) - 560*((if a.pure then a.g else 0):Int) - 280*((a.h*a.mt):Int) - 240*((a.h*a.mf):Int) + 160*((en a.n a.h):Int) + 80*((if a.extra then a.mt else 0):Int) + 368*(a.owners:Int) - 78*(a.visibleRoom l:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 78 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 78 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P27SevenTenT001D9X3X2X2Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨3,9⟩
def ZScore (a:Atom):Int:=(-28010:Int)*probe0 a+((-24768:Int)*probe1 a+((728:Int)*mixedUseFn a+((1944:Int)*mixedFringeFn a+((-480:Int)*fringeRefund1 a+((-360:Int)*fringeRefund2 a+((184:Int)*fringeDebit4 a+(0)))))))
theorem sumZ (L:Ledger):L.total ZScore=(-28010:Int)*L.total probe0+((-24768:Int)*L.total probe1+((728:Int)*L.total mixedUseFn+((1944:Int)*L.total mixedFringeFn+((-480:Int)*L.total fringeRefund1+((-360:Int)*L.total fringeRefund2+((184:Int)*L.total fringeDebit4+(0))))))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![90792,44572,0,0,57424],![32424,4776,0,11880,1472,0,1568,1568,9692,868,0,0,3136,3201,0,368,0],78⟩
def priceZ (a:Atom):Int:=(![90792,44572,0,0,57424] : Fin 5→Int) a.role - 32424*(a.n:Int) - 4776*(a.t:Int) - 11880*((if a.pure then a.v else 0):Int) - 1472*((if a.pure then a.g else 0):Int) - 1568*((a.h*a.mt):Int) - 1568*((a.h*a.mf):Int) + 9692*((en a.n a.h):Int) + 868*((a.n*a.v):Int) + 3136*((if a.extra then a.mt else 0):Int) + 3201*((if a.extra then a.mf else 0):Int) - 368*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 78*(a.owners:Int) - 368*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 368 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 368 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P27SevenTenT001D9X3X2X2Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D9X3X2X2L2
