import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D9X1X4X2WinData
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D9X1X4X2L0
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ3T000D9X1X4X2Base
abbrev capW:Meter:=⟨2,9⟩
def WScore (a:Atom):Int:=0
theorem sumW (L:Ledger):L.total WScore=0:=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![3,0,0,0,0],![0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![3,0,0,0,0] : Fin 5→Int) a.role - 1*(a.t:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D9X1X4X2WinData.lOk (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,9⟩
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
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D9X1X4X2L0
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D9X1X4X2L1
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ3T000D9X1X4X2Base
abbrev capW:Meter:=⟨4,9⟩
def WScore (a:Atom):Int:=(180:Int)*fringeDebit1 a+((-15:Int)*tagRefund4 a+(0))
theorem sumW (L:Ledger):L.total WScore=(180:Int)*L.total fringeDebit1+((-15:Int)*L.total tagRefund4+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![1575,-180,0,0,0],![60,75,0,270,0,0,60,60,0,0,0,0,0,0,0,0,0],120⟩
def priceW (a:Atom):Int:=(![1575,-180,0,0,0] : Fin 5→Int) a.role - 60*(a.n:Int) - 75*(a.t:Int) - 270*((if a.pure then a.v else 0):Int) - 60*((a.h*a.mt):Int) - 60*((a.h*a.mf):Int) + 120*(a.owners:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D9X1X4X2WinData.lOk (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,9⟩
def ZScore (a:Atom):Int:=(21624:Int)*probe0 a+((96:Int)*fringeFeeFn a+((336:Int)*primaryFringeFn a+((-180:Int)*fringeRefund1 a+((15:Int)*tagDebit4 a+(0)))))
theorem sumZ (L:Ledger):L.total ZScore=(21624:Int)*L.total probe0+((96:Int)*L.total fringeFeeFn+((336:Int)*L.total primaryFringeFn+((-180:Int)*L.total fringeRefund1+((15:Int)*L.total tagDebit4+(0))))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![18224,1040,0,0,0],![1008,14208,0,0,2160,476,0,24,488,0,1825,0,0,48,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![18224,1040,0,0,0] : Fin 5→Int) a.role - 1008*(a.n:Int) - 14208*(a.t:Int) - 2160*((if a.pure then a.g else 0):Int) - 476*((if a.pure then a.b else 0):Int) - 24*((a.h*a.mf):Int) + 488*((en a.n a.h):Int) + 1825*((ce a.t a.g):Int) + 48*((if a.extra then a.mf else 0):Int) - 120*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 120 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 120 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D9X1X4X2WinData.rOk (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D9X1X4X2L1
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D9X1X4X2L2
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ3T000D9X1X4X2Base
abbrev capW:Meter:=⟨4,9⟩
def WScore (a:Atom):Int:=(1404:Int)*fringeDebit2 a+((663:Int)*fringeDebit4 a+(0))
theorem sumW (L:Ledger):L.total WScore=(1404:Int)*L.total fringeDebit2+((663:Int)*L.total fringeDebit4+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![14040,-5460,0,0,0],![156,0,0,0,0,0,468,936,0,0,0,0,0,0,0,4212,0],1092⟩
def priceW (a:Atom):Int:=(![14040,-5460,0,0,0] : Fin 5→Int) a.role - 156*(a.n:Int) - 468*((a.h*a.mt):Int) - 936*((a.h*a.mf):Int) - 4212*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 1092*(a.owners:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D9X1X4X2WinData.lOk (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,2⟩
def ZScore (a:Atom):Int:=(-53608:Int)*probe0 a+((392:Int)*primaryFringeFn a+((-1404:Int)*fringeRefund2 a+((-663:Int)*fringeRefund4 a+(0))))
theorem sumZ (L:Ledger):L.total ZScore=(-53608:Int)*L.total probe0+((392:Int)*L.total primaryFringeFn+((-1404:Int)*L.total fringeRefund2+((-663:Int)*L.total fringeRefund4+(0)))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![87824,1680,0,0,0],![1288,6048,0,0,6440,4134,0,168,448,0,0,0,0,336,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![87824,1680,0,0,0] : Fin 5→Int) a.role - 1288*(a.n:Int) - 6048*(a.t:Int) - 6440*((if a.pure then a.g else 0):Int) - 4134*((if a.pure then a.b else 0):Int) - 168*((a.h*a.mf):Int) + 448*((en a.n a.h):Int) + 336*((if a.extra then a.mf else 0):Int) - 1092*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 1092 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 1092 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D9X1X4X2WinData.rOk (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D9X1X4X2L2
