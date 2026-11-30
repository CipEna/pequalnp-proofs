import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X1X3X2Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X1X3X2Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D10X1X3X2L1
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D10X1X3X2Base
abbrev capW:Meter:=⟨3,10⟩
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
abbrev capZ:Meter:=⟨1,10⟩
def ZScore (a:Atom):Int:=(12:Int)*probe0 a+((11:Int)*primaryTagFn a+(0))
theorem sumZ (L:Ledger):L.total ZScore=(12:Int)*L.total probe0+((11:Int)*L.total primaryTagFn+(0)):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![78,42,0,0,42],![36,2,0,4,0,0,4,1,10,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![78,42,0,0,42] : Fin 5→Int) a.role - 36*(a.n:Int) - 2*(a.t:Int) - 4*((if a.pure then a.v else 0):Int) - 4*((a.h*a.mt):Int) - 1*((a.h*a.mf):Int) + 10*((en a.n a.h):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P23D10X1X3X2Data.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D10X1X3X2L1
