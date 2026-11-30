import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D8X2X4X2WinData
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D8X2X4X2L9
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ3T000D8X2X4X2Base
abbrev capW:Meter:=⟨4,8⟩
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
abbrev capZ:Meter:=⟨2,2⟩
def ZScore (a:Atom):Int:=(-22:Int)*probe2 a+((5:Int)*tagFeeFn a+((2:Int)*primaryFringeFn a+((2:Int)*primaryTagFn a+(0))))
theorem sumZ (L:Ledger):L.total ZScore=(-22:Int)*L.total probe2+((5:Int)*L.total tagFeeFn+((2:Int)*L.total primaryFringeFn+((2:Int)*L.total primaryTagFn+(0)))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![47,6,0,0,0],![6,8,0,0,5,0,0,0,1,0,0,0,0,0,0,3,0],0⟩
def priceZ (a:Atom):Int:=(![47,6,0,0,0] : Fin 5→Int) a.role - 6*(a.n:Int) - 8*(a.t:Int) - 5*((if a.pure then a.g else 0):Int) + 1*((en a.n a.h):Int) - 3*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D8X2X4X2WinData.rOk (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D8X2X4X2L9
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D8X2X4X2L10
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ3T000D8X2X4X2Base
abbrev capW:Meter:=⟨4,8⟩
def WScore (a:Atom):Int:=(-5:Int)*probe3 a+((1:Int)*tagFeeFn a+((30:Int)*primaryTagFn a+((30:Int)*fringeDebit2 a+((3:Int)*fringeDebit4 a+(0)))))
theorem sumW (L:Ledger):L.total WScore=(-5:Int)*L.total probe3+((1:Int)*L.total tagFeeFn+((30:Int)*L.total primaryTagFn+((30:Int)*L.total fringeDebit2+((3:Int)*L.total fringeDebit4+(0))))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![236,0,0,0,0],![72,6,0,52,0,0,9,12,15,0,0,0,9,12,0,0,0],0⟩
def priceW (a:Atom):Int:=(![236,0,0,0,0] : Fin 5→Int) a.role - 72*(a.n:Int) - 6*(a.t:Int) - 52*((if a.pure then a.v else 0):Int) - 9*((a.h*a.mt):Int) - 12*((a.h*a.mf):Int) + 15*((en a.n a.h):Int) + 9*((if a.extra then a.mt else 0):Int) + 12*((if a.extra then a.mf else 0):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D8X2X4X2WinData.lOk (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨2,8⟩
def ZScore (a:Atom):Int:=(-270:Int)*probe2 a+((-30:Int)*fringeRefund2 a+((-3:Int)*fringeRefund4 a+(0)))
theorem sumZ (L:Ledger):L.total ZScore=(-270:Int)*L.total probe2+((-30:Int)*L.total fringeRefund2+((-3:Int)*L.total fringeRefund4+(0))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![288,0,0,0,0],![0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![288,0,0,0,0] : Fin 5→Int) a.role - 6*(a.t:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D8X2X4X2WinData.rOk (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D8X2X4X2L10
