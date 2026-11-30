import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D9X1X4X2WinData
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D9X1X4X2L6
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ3T000D9X1X4X2Base
abbrev capW:Meter:=⟨4,9⟩
def WScore (a:Atom):Int:=(-234:Int)*probe4 a+((156:Int)*fringeDebit2 a+((78:Int)*fringeDebit4 a+(0)))
theorem sumW (L:Ledger):L.total WScore=(-234:Int)*L.total probe4+((156:Int)*L.total fringeDebit2+((78:Int)*L.total fringeDebit4+(0))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![1170,-624,0,0,0],![0,0,0,0,0,0,39,78,0,0,0,0,0,0,0,351,0],78⟩
def priceW (a:Atom):Int:=(![1170,-624,0,0,0] : Fin 5→Int) a.role - 39*((a.h*a.mt):Int) - 78*((a.h*a.mf):Int) - 351*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 78*(a.owners:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D9X1X4X2WinData.lOk (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,9⟩
def ZScore (a:Atom):Int:=(-5328:Int)*probe0 a+((30:Int)*primaryFringeFn a+((-156:Int)*fringeRefund2 a+((-78:Int)*fringeRefund4 a+(0))))
theorem sumZ (L:Ledger):L.total ZScore=(-5328:Int)*L.total probe0+((30:Int)*L.total primaryFringeFn+((-156:Int)*L.total fringeRefund2+((-78:Int)*L.total fringeRefund4+(0)))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![6888,120,0,0,0],![104,0,0,0,456,222,0,12,44,0,0,0,0,24,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![6888,120,0,0,0] : Fin 5→Int) a.role - 104*(a.n:Int) - 456*((if a.pure then a.g else 0):Int) - 222*((if a.pure then a.b else 0):Int) - 12*((a.h*a.mf):Int) + 44*((en a.n a.h):Int) + 24*((if a.extra then a.mf else 0):Int) - 78*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 78 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 78 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D9X1X4X2WinData.rOk (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D9X1X4X2L6
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D9X1X4X2L7
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ3T000D9X1X4X2Base
abbrev capW:Meter:=⟨4,9⟩
def WScore (a:Atom):Int:=(9:Int)*probe1 a+((-7:Int)*probe2 a+((1:Int)*primaryTagFn a+((1:Int)*fringeDebit1 a+((1:Int)*fringeDebit2 a+(0)))))
theorem sumW (L:Ledger):L.total WScore=(9:Int)*L.total probe1+((-7:Int)*L.total probe2+((1:Int)*L.total primaryTagFn+((1:Int)*L.total fringeDebit1+((1:Int)*L.total fringeDebit2+(0))))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![20,-2,0,0,0],![1,0,0,0,0,0,1,1,0,0,0,0,1,1,0,4,0],0⟩
def priceW (a:Atom):Int:=(![20,-2,0,0,0] : Fin 5→Int) a.role - 1*(a.n:Int) - 1*((a.h*a.mt):Int) - 1*((a.h*a.mf):Int) + 1*((if a.extra then a.mt else 0):Int) + 1*((if a.extra then a.mf else 0):Int) - 4*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D9X1X4X2WinData.lOk (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,9⟩
def ZScore (a:Atom):Int:=(-12:Int)*probe0 a+((-1:Int)*fringeRefund1 a+((-1:Int)*fringeRefund2 a+(0)))
theorem sumZ (L:Ledger):L.total ZScore=(-12:Int)*L.total probe0+((-1:Int)*L.total fringeRefund1+((-1:Int)*L.total fringeRefund2+(0))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![12,0,0,0,0],![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![12,0,0,0,0] : Fin 5→Int) a.role + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D9X1X4X2WinData.rOk (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D9X1X4X2L7
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D9X1X4X2L8
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ3T000D9X1X4X2Base
abbrev capW:Meter:=⟨4,9⟩
def WScore (a:Atom):Int:=(-468:Int)*probe1 a+((117:Int)*fringeDebit2 a+((78:Int)*fringeDebit4 a+(0)))
theorem sumW (L:Ledger):L.total WScore=(-468:Int)*L.total probe1+((117:Int)*L.total fringeDebit2+((78:Int)*L.total fringeDebit4+(0))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![1170,-156,0,0,0],![468,0,0,351,0,0,39,78,234,0,0,0,39,78,0,0,0],78⟩
def priceW (a:Atom):Int:=(![1170,-156,0,0,0] : Fin 5→Int) a.role - 468*(a.n:Int) - 351*((if a.pure then a.v else 0):Int) - 39*((a.h*a.mt):Int) - 78*((a.h*a.mf):Int) + 234*((en a.n a.h):Int) + 39*((if a.extra then a.mt else 0):Int) + 78*((if a.extra then a.mf else 0):Int) + 78*(a.owners:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D9X1X4X2WinData.lOk (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,9⟩
def ZScore (a:Atom):Int:=(-5016:Int)*probe0 a+((30:Int)*primaryFringeFn a+((-117:Int)*fringeRefund2 a+((-78:Int)*fringeRefund4 a+(0))))
theorem sumZ (L:Ledger):L.total ZScore=(-5016:Int)*L.total probe0+((30:Int)*L.total primaryFringeFn+((-117:Int)*L.total fringeRefund2+((-78:Int)*L.total fringeRefund4+(0)))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![6576,120,0,0,0],![104,0,0,0,456,222,0,12,44,0,0,0,0,24,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![6576,120,0,0,0] : Fin 5→Int) a.role - 104*(a.n:Int) - 456*((if a.pure then a.g else 0):Int) - 222*((if a.pure then a.b else 0):Int) - 12*((a.h*a.mf):Int) + 44*((en a.n a.h):Int) + 24*((if a.extra then a.mf else 0):Int) - 78*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 78 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 78 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D9X1X4X2WinData.rOk (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D9X1X4X2L8
