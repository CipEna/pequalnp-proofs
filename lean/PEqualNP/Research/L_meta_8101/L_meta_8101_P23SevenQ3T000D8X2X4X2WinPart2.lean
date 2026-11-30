import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D8X2X4X2WinData
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D8X2X4X2L6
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
abbrev capZ:Meter:=⟨2,8⟩
def ZScore (a:Atom):Int:=(4:Int)*probe2 a+((2:Int)*fringeFeeFn a+(0))
theorem sumZ (L:Ledger):L.total ZScore=(4:Int)*L.total probe2+((2:Int)*L.total fringeFeeFn+(0)):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![8,2,0,0,0],![2,4,0,0,0,2,0,0,1,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![8,2,0,0,0] : Fin 5→Int) a.role - 2*(a.n:Int) - 4*(a.t:Int) - 2*((if a.pure then a.b else 0):Int) + 1*((en a.n a.h):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D8X2X4X2WinData.rOk (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D8X2X4X2L6
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D8X2X4X2L7
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ3T000D8X2X4X2Base
abbrev capW:Meter:=⟨4,8⟩
def WScore (a:Atom):Int:=(6:Int)*probe3 a+(0)
theorem sumW (L:Ledger):L.total WScore=(6:Int)*L.total probe3+(0):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![1,0,0,0,0],![0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![1,0,0,0,0] : Fin 5→Int) a.role - 1*((if a.pure then a.g else 0):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D8X2X4X2WinData.lOk (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨2,8⟩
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
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D8X2X4X2L7
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D8X2X4X2L8
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ3T000D8X2X4X2Base
abbrev capW:Meter:=⟨4,2⟩
def WScore (a:Atom):Int:=(-26:Int)*probe3 a+((-6:Int)*tagRefund3 a+(0))
theorem sumW (L:Ledger):L.total WScore=(-26:Int)*L.total probe3+((-6:Int)*L.total tagRefund3+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![152,0,0,0,0],![0,38,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![152,0,0,0,0] : Fin 5→Int) a.role - 38*(a.t:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D8X2X4X2WinData.lOk (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨2,8⟩
def ZScore (a:Atom):Int:=(-80:Int)*probe2 a+((1:Int)*primaryFringeFn a+((6:Int)*tagDebit3 a+(0)))
theorem sumZ (L:Ledger):L.total ZScore=(-80:Int)*L.total probe2+((1:Int)*L.total primaryFringeFn+((6:Int)*L.total tagDebit3+(0))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![98,4,0,0,0],![4,18,0,0,6,12,0,0,2,0,0,0,0,0,0,2,0],0⟩
def priceZ (a:Atom):Int:=(![98,4,0,0,0] : Fin 5→Int) a.role - 4*(a.n:Int) - 18*(a.t:Int) - 6*((if a.pure then a.g else 0):Int) - 12*((if a.pure then a.b else 0):Int) + 2*((en a.n a.h):Int) - 2*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D8X2X4X2WinData.rOk (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D8X2X4X2L8
