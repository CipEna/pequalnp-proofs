import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD6X4X3X3Codes
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD6X4X3X3L3
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD6X4X3X3Base
abbrev capW:Meter:=⟨3,6⟩
def WScore (a:Atom):Int:=(-918:Int)*probe0 a+((-153:Int)*fringeRefund2 a+(0))
theorem sumW (L:Ledger):L.total WScore=(-918:Int)*L.total probe0+((-153:Int)*L.total fringeRefund2+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![918,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![918,0,0,0,0] : Fin 5→Int) a.role + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD6X4X3X3Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨4,6⟩
def ZScore (a:Atom):Int:=(1684:Int)*probe1 a+((348:Int)*primaryFringeFn a+((1020:Int)*primaryTagFn a+((153:Int)*fringeDebit2 a+((36:Int)*tagSpillFn a+(0)))))
theorem sumZ (L:Ledger):L.total ZScore=(1684:Int)*L.total probe1+((348:Int)*L.total primaryFringeFn+((1020:Int)*L.total primaryTagFn+((153:Int)*L.total fringeDebit2+((36:Int)*L.total tagSpillFn+(0))))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![11224,4416,0,0,0],![4722,474,0,0,36,0,554,306,1458,0,0,0,955,306,0,1204,0],0⟩
def priceZ (a:Atom):Int:=(![11224,4416,0,0,0] : Fin 5→Int) a.role - 4722*(a.n:Int) - 474*(a.t:Int) - 36*((if a.pure then a.g else 0):Int) - 554*((a.h*a.mt):Int) - 306*((a.h*a.mf):Int) + 1458*((en a.n a.h):Int) + 955*((if a.extra then a.mt else 0):Int) + 306*((if a.extra then a.mf else 0):Int) - 1204*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD6X4X3X3Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD6X4X3X3L3
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD6X4X3X3L4
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD6X4X3X3Base
abbrev capW:Meter:=⟨3,6⟩
def WScore (a:Atom):Int:=(-504:Int)*probe0 a+((-84:Int)*fringeRefund2 a+(0))
theorem sumW (L:Ledger):L.total WScore=(-504:Int)*L.total probe0+((-84:Int)*L.total fringeRefund2+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![504,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![504,0,0,0,0] : Fin 5→Int) a.role + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD6X4X3X3Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨4,6⟩
def ZScore (a:Atom):Int:=(-358:Int)*probe1 a+((522:Int)*primaryTagFn a+((84:Int)*fringeDebit2 a+((14:Int)*tagSpillFn a+(0))))
theorem sumZ (L:Ledger):L.total ZScore=(-358:Int)*L.total probe1+((522:Int)*L.total primaryTagFn+((84:Int)*L.total fringeDebit2+((14:Int)*L.total tagSpillFn+(0)))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![4294,1296,0,0,0],![1464,142,111,0,0,0,111,120,334,0,0,0,111,120,0,634,0],0⟩
def priceZ (a:Atom):Int:=(![4294,1296,0,0,0] : Fin 5→Int) a.role - 1464*(a.n:Int) - 142*(a.t:Int) - 111*((if a.pure then a.h else 0):Int) - 111*((a.h*a.mt):Int) - 120*((a.h*a.mf):Int) + 334*((en a.n a.h):Int) + 111*((if a.extra then a.mt else 0):Int) + 120*((if a.extra then a.mf else 0):Int) - 634*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD6X4X3X3Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD6X4X3X3L4
