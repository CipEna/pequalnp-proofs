import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D9X1X4X2WinData
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D9X1X4X2L3
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ3T000D9X1X4X2Base
abbrev capW:Meter:=⟨4,9⟩
def WScore (a:Atom):Int:=(20:Int)*probe1 a+((20:Int)*probe2 a+((1356:Int)*probe3 a+((44:Int)*tagFeeFn a+((32:Int)*primaryTagFn a+((8:Int)*fringeDebit1 a+((22:Int)*fringeDebit2 a+((8:Int)*fringeDebit4 a+((-79:Int)*tagRefund4 a+(0)))))))))
theorem sumW (L:Ledger):L.total WScore=(20:Int)*L.total probe1+((20:Int)*L.total probe2+((1356:Int)*L.total probe3+((44:Int)*L.total tagFeeFn+((32:Int)*L.total primaryTagFn+((8:Int)*L.total fringeDebit1+((22:Int)*L.total fringeDebit2+((8:Int)*L.total fringeDebit4+((-79:Int)*L.total tagRefund4+(0))))))))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![1024,-32,0,0,0],![52,196,0,0,0,0,10,12,0,0,0,0,10,12,0,60,0],0⟩
def priceW (a:Atom):Int:=(![1024,-32,0,0,0] : Fin 5→Int) a.role - 52*(a.n:Int) - 196*(a.t:Int) - 10*((a.h*a.mt):Int) - 12*((a.h*a.mf):Int) + 10*((if a.extra then a.mt else 0):Int) + 12*((if a.extra then a.mf else 0):Int) - 60*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D9X1X4X2WinData.lOk (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,9⟩
def ZScore (a:Atom):Int:=(-1536:Int)*probe0 a+((-8:Int)*fringeRefund1 a+((-22:Int)*fringeRefund2 a+((-8:Int)*fringeRefund4 a+((79:Int)*tagDebit4 a+(0)))))
theorem sumZ (L:Ledger):L.total ZScore=(-1536:Int)*L.total probe0+((-8:Int)*L.total fringeRefund1+((-22:Int)*L.total fringeRefund2+((-8:Int)*L.total fringeRefund4+((79:Int)*L.total tagDebit4+(0))))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![1773,0,0,0,0],![0,316,0,0,79,221,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![1773,0,0,0,0] : Fin 5→Int) a.role - 316*(a.t:Int) - 79*((if a.pure then a.g else 0):Int) - 221*((if a.pure then a.b else 0):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D9X1X4X2WinData.rOk (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D9X1X4X2L3
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D9X1X4X2L4
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ3T000D9X1X4X2Base
abbrev capW:Meter:=⟨4,9⟩
def WScore (a:Atom):Int:=(2:Int)*probe1 a+((7:Int)*probe5 a+((1:Int)*primaryTagFn a+((1:Int)*fringeDebit1 a+((1:Int)*fringeDebit2 a+(0)))))
theorem sumW (L:Ledger):L.total WScore=(2:Int)*L.total probe1+((7:Int)*L.total probe5+((1:Int)*L.total primaryTagFn+((1:Int)*L.total fringeDebit1+((1:Int)*L.total fringeDebit2+(0))))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![20,-2,0,0,0],![1,0,0,4,0,0,1,1,0,0,0,0,1,1,0,0,0],0⟩
def priceW (a:Atom):Int:=(![20,-2,0,0,0] : Fin 5→Int) a.role - 1*(a.n:Int) - 4*((if a.pure then a.v else 0):Int) - 1*((a.h*a.mt):Int) - 1*((a.h*a.mf):Int) + 1*((if a.extra then a.mt else 0):Int) + 1*((if a.extra then a.mf else 0):Int) + WScore a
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
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D9X1X4X2L4
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D9X1X4X2L5
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ3T000D9X1X4X2Base
abbrev capW:Meter:=⟨4,9⟩
def WScore (a:Atom):Int:=(2:Int)*probe1 a+((10:Int)*probe2 a+((-4:Int)*probe3 a+((20:Int)*probe4 a+((-12:Int)*probe5 a+((12:Int)*primaryTagFn a+((3:Int)*fringeDebit4 a+(0)))))))
theorem sumW (L:Ledger):L.total WScore=(2:Int)*L.total probe1+((10:Int)*L.total probe2+((-4:Int)*L.total probe3+((20:Int)*L.total probe4+((-12:Int)*L.total probe5+((12:Int)*L.total primaryTagFn+((3:Int)*L.total fringeDebit4+(0))))))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![44,10,0,0,0],![22,2,0,10,0,0,1,2,0,0,0,0,1,2,0,2,4],0⟩
def priceW (a:Atom):Int:=(![44,10,0,0,0] : Fin 5→Int) a.role - 22*(a.n:Int) - 2*(a.t:Int) - 10*((if a.pure then a.v else 0):Int) - 1*((a.h*a.mt):Int) - 2*((a.h*a.mf):Int) + 1*((if a.extra then a.mt else 0):Int) + 2*((if a.extra then a.mf else 0):Int) - 2*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 4*((tailCost a):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D9X1X4X2WinData.lOk (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,9⟩
def ZScore (a:Atom):Int:=(-30:Int)*probe0 a+((-3:Int)*fringeRefund4 a+(0))
theorem sumZ (L:Ledger):L.total ZScore=(-30:Int)*L.total probe0+((-3:Int)*L.total fringeRefund4+(0)):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![48,0,0,0,0],![0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![48,0,0,0,0] : Fin 5→Int) a.role - 6*(a.t:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D9X1X4X2WinData.rOk (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D9X1X4X2L5
