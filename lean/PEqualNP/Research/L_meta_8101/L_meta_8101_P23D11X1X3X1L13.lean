import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1Data
import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X3X1Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D11X1X3X1L13
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D11X1X3X1Base
abbrev capW:Meter:=⟨3,11⟩
def WScore (a:Atom):Int:=(21:Int)*probe11 a+((183:Int)*probe8 a+(0))
theorem sumW (L:Ledger):L.total WScore=(21:Int)*L.total probe11+((183:Int)*L.total probe8+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![564,72,0,0,168],![64,24,0,84,24,0,24,21,28,0,8,0,51,42,0,0,15],0⟩
def priceW (a:Atom):Int:=(![564,72,0,0,168] : Fin 5→Int) a.role - 64*(a.n:Int) - 24*(a.t:Int) - 84*((if a.pure then a.v else 0):Int) - 24*((if a.pure then a.g else 0):Int) - 24*((a.h*a.mt):Int) - 21*((a.h*a.mf):Int) + 28*((en a.n a.h):Int) + 8*((ce a.t a.g):Int) + 51*((if a.extra then a.mt else 0):Int) + 42*((if a.extra then a.mf else 0):Int) + 15*((tailCost a):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P23D11X1X3X1Data.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,11⟩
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
end Cached8101.Cross.BlockBudget.Front21.P23D11X1X3X1L13
