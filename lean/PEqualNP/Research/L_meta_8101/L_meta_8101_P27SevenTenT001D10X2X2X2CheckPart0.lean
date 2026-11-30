import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D10X2X2X2Codes
namespace Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D10X2X2X2L0
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P27SevenTenT001D10X2X2X2Base
abbrev capW:Meter:=⟨2,10⟩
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
abbrev capZ:Meter:=⟨2,10⟩
def ZScore (a:Atom):Int:=(234:Int)*probe0 a+(0)
theorem sumZ (L:Ledger):L.total ZScore=(234:Int)*L.total probe0+(0):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![537,180,0,0,456],![166,117,15,36,0,0,21,9,76,0,0,0,42,18,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![537,180,0,0,456] : Fin 5→Int) a.role - 166*(a.n:Int) - 117*(a.t:Int) - 15*((if a.pure then a.h else 0):Int) - 36*((if a.pure then a.v else 0):Int) - 21*((a.h*a.mt):Int) - 9*((a.h*a.mf):Int) + 76*((en a.n a.h):Int) + 42*((if a.extra then a.mt else 0):Int) + 18*((if a.extra then a.mf else 0):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P27SevenTenT001D10X2X2X2Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D10X2X2X2L0
namespace Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D10X2X2X2L1
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P27SevenTenT001D10X2X2X2Base
abbrev capW:Meter:=⟨2,10⟩
def WScore (a:Atom):Int:=(260970:Int)*mixedUseFn a+((174870:Int)*mixedFringeFn a+((19024:Int)*fringeDebit3 a+((-17245:Int)*fringeRefund1 a+((-11790:Int)*fringeRefund4 a+((-19120:Int)*tagRefund2 a+(0))))))
theorem sumW (L:Ledger):L.total WScore=(260970:Int)*L.total mixedUseFn+((174870:Int)*L.total mixedFringeFn+((19024:Int)*L.total fringeDebit3+((-17245:Int)*L.total fringeRefund1+((-11790:Int)*L.total fringeRefund4+((-19120:Int)*L.total tagRefund2+(0)))))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![613980,-57072,0,0,103320],![28700,92730,2050,55760,0,0,17220,14760,8610,0,0,0,25830,14760,0,0,0],28700⟩
def priceW (a:Atom):Int:=(![613980,-57072,0,0,103320] : Fin 5→Int) a.role - 28700*(a.n:Int) - 92730*(a.t:Int) - 2050*((if a.pure then a.h else 0):Int) - 55760*((if a.pure then a.v else 0):Int) - 17220*((a.h*a.mt):Int) - 14760*((a.h*a.mf):Int) + 8610*((en a.n a.h):Int) + 25830*((if a.extra then a.mt else 0):Int) + 14760*((if a.extra then a.mf else 0):Int) + 28700*(a.owners:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P27SevenTenT001D10X2X2X2Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,10⟩
def ZScore (a:Atom):Int:=(-1208004:Int)*probe0 a+((174870:Int)*mixedUseFn a+((260970:Int)*mixedFringeFn a+((-19024:Int)*fringeRefund3 a+((17245:Int)*fringeDebit1 a+((11790:Int)*fringeDebit4 a+((19120:Int)*tagDebit2 a+(0)))))))
theorem sumZ (L:Ledger):L.total ZScore=(-1208004:Int)*L.total probe0+((174870:Int)*L.total mixedUseFn+((260970:Int)*L.total mixedFringeFn+((-19024:Int)*L.total fringeRefund3+((17245:Int)*L.total fringeDebit1+((11790:Int)*L.total fringeDebit4+((19120:Int)*L.total tagDebit2+(0))))))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![6209814,1031535,0,0,1469040],![821955,213110,524610,396460,0,194086,99115,99115,273985,0,0,0,198230,198230,0,146170,0],0⟩
def priceZ (a:Atom):Int:=(![6209814,1031535,0,0,1469040] : Fin 5→Int) a.role - 821955*(a.n:Int) - 213110*(a.t:Int) - 524610*((if a.pure then a.h else 0):Int) - 396460*((if a.pure then a.v else 0):Int) - 194086*((if a.pure then a.b else 0):Int) - 99115*((a.h*a.mt):Int) - 99115*((a.h*a.mf):Int) + 273985*((en a.n a.h):Int) + 198230*((if a.extra then a.mt else 0):Int) + 198230*((if a.extra then a.mf else 0):Int) - 146170*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) - 28700*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 28700 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 28700 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P27SevenTenT001D10X2X2X2Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D10X2X2X2L1
namespace Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D10X2X2X2L2
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P27SevenTenT001D10X2X2X2Base
abbrev capW:Meter:=⟨2,10⟩
def WScore (a:Atom):Int:=(5:Int)*probe1 a+(0)
theorem sumW (L:Ledger):L.total WScore=(5:Int)*L.total probe1+(0):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![2,0,0,0,0],![0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![2,0,0,0,0] : Fin 5→Int) a.role - 1*((if a.pure then a.g else 0):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P27SevenTenT001D10X2X2X2Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨2,10⟩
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
end Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D10X2X2X2L2
