import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D11X1X3X1L19
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D11X1X3X1Base
abbrev capW:Meter:=⟨3,11⟩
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
abbrev capZ:Meter:=⟨1,11⟩
def ZScore (a:Atom):Int:=(-6:Int)*probe16 a+((4:Int)*fringeFeeFn a+(0))
theorem sumZ (L:Ledger):L.total ZScore=(-6:Int)*L.total probe16+((4:Int)*L.total fringeFeeFn+(0)):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![6,2,0,0,6],![2,2,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![6,2,0,0,6] : Fin 5→Int) a.role - 2*(a.n:Int) - 2*(a.t:Int) + 1*((en a.n a.h):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P23D11X1X3X1Data.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D11X1X3X1L19
