import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X1X4X1Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D10X1X4X1Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D10X1X4X1L4
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D10X1X4X1Base
abbrev capW:Meter:=⟨4,2⟩
def WScore (a:Atom):Int:=(-20:Int)*probe1 a+((-68:Int)*probe2 a+(0))
theorem sumW (L:Ledger):L.total WScore=(-20:Int)*L.total probe1+((-68:Int)*L.total probe2+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![156,108,0,0,56],![40,0,0,28,0,0,8,7,20,0,0,0,16,14,0,0,4],0⟩
def priceW (a:Atom):Int:=(![156,108,0,0,56] : Fin 5→Int) a.role - 40*(a.n:Int) - 28*((if a.pure then a.v else 0):Int) - 8*((a.h*a.mt):Int) - 7*((a.h*a.mf):Int) + 20*((en a.n a.h):Int) + 16*((if a.extra then a.mt else 0):Int) + 14*((if a.extra then a.mf else 0):Int) + 4*((tailCost a):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P23D10X1X4X1Data.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,10⟩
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
end Cached8101.Cross.BlockBudget.Front21.P23D10X1X4X1L4
