import PEqualNP.Research.L_meta_8101.L_meta_8101_P28ExistingSquareK6P2Q2T000D4X6X5X1Codes
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X6X5X1L3
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P28ExistingSquareK6P2Q2T000D4X6X5X1Base
abbrev capW:Meter:=⟨5,4⟩
def WScore (a:Atom):Int:=(9:Int)*primaryTagFn a+(0)
theorem sumW (L:Ledger):L.total WScore=(9:Int)*L.total primaryTagFn+(0):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![60,20,0,0,0],![20,1,0,0,0,0,3,2,4,0,0,0,3,2,0,8,4],0⟩
def priceW (a:Atom):Int:=(![60,20,0,0,0] : Fin 5→Int) a.role - 20*(a.n:Int) - 1*(a.t:Int) - 3*((a.h*a.mt):Int) - 2*((a.h*a.mf):Int) + 4*((en a.n a.h):Int) + 3*((if a.extra then a.mt else 0):Int) + 2*((if a.extra then a.mf else 0):Int) - 8*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 4*((tailCost a):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D4X6X5X1Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨6,4⟩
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
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D4X6X5X1L3
