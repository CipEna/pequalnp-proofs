import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D8X2X4X2WinData
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D8X2X4X2L3
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ3T000D8X2X4X2Base
abbrev capW:Meter:=⟨3,8⟩
def WScore (a:Atom):Int:=(22:Int)*probe1 a+((-3:Int)*tagRefund4 a+(0))
theorem sumW (L:Ledger):L.total WScore=(22:Int)*L.total probe1+((-3:Int)*L.total tagRefund4+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![84,0,0,0,0],![0,28,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![84,0,0,0,0] : Fin 5→Int) a.role - 28*(a.t:Int) + 3*((ce a.t a.g):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D8X2X4X2WinData.lOk (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨2,8⟩
def ZScore (a:Atom):Int:=(24:Int)*probe2 a+((3:Int)*tagDebit4 a+(0))
theorem sumZ (L:Ledger):L.total ZScore=(24:Int)*L.total probe2+((3:Int)*L.total tagDebit4+(0)):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![48,12,0,0,0],![12,36,0,0,0,12,0,0,6,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![48,12,0,0,0] : Fin 5→Int) a.role - 12*(a.n:Int) - 36*(a.t:Int) - 12*((if a.pure then a.b else 0):Int) + 6*((en a.n a.h):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D8X2X4X2WinData.rOk (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D8X2X4X2L3
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D8X2X4X2L4
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ3T000D8X2X4X2Base
abbrev capW:Meter:=⟨3,8⟩
def WScore (a:Atom):Int:=(11:Int)*probe1 a+((-2:Int)*tagRefund3 a+(0))
theorem sumW (L:Ledger):L.total WScore=(11:Int)*L.total probe1+((-2:Int)*L.total tagRefund3+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![42,0,0,0,0],![0,14,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![42,0,0,0,0] : Fin 5→Int) a.role - 14*(a.t:Int) + 1*((ce a.t a.g):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D8X2X4X2WinData.lOk (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨2,8⟩
def ZScore (a:Atom):Int:=(-32:Int)*probe2 a+((2:Int)*tagDebit3 a+(0))
theorem sumZ (L:Ledger):L.total ZScore=(-32:Int)*L.total probe2+((2:Int)*L.total tagDebit3+(0)):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![38,0,0,0,0],![0,6,0,0,2,6,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![38,0,0,0,0] : Fin 5→Int) a.role - 6*(a.t:Int) - 2*((if a.pure then a.g else 0):Int) - 6*((if a.pure then a.b else 0):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D8X2X4X2WinData.rOk (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D8X2X4X2L4
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D8X2X4X2L5
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ3T000D8X2X4X2Base
abbrev capW:Meter:=⟨3,8⟩
def WScore (a:Atom):Int:=(-6:Int)*probe1 a+(0)
theorem sumW (L:Ledger):L.total WScore=(-6:Int)*L.total probe1+(0):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![7,0,0,0,0],![0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![7,0,0,0,0] : Fin 5→Int) a.role - 1*((if a.pure then a.g else 0):Int) + WScore a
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
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D8X2X4X2L5
