import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D11X1X2X2Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D11X1X2X2L0
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D11X1X2X2Base
abbrev capW:Meter:=⟨2,11⟩
def WScore (a:Atom):Int:=0
theorem sumW (L:Ledger):L.total WScore=0:=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![564,86,0,0,210],![74,44,18,0,36,0,18,0,31,0,6,0,65,0,0,24,0],0⟩
def priceW (a:Atom):Int:=(![564,86,0,0,210] : Fin 5→Int) a.role - 74*(a.n:Int) - 44*(a.t:Int) - 18*((if a.pure then a.h else 0):Int) - 36*((if a.pure then a.g else 0):Int) - 18*((a.h*a.mt):Int) + 31*((en a.n a.h):Int) + 6*((ce a.t a.g):Int) + 65*((if a.extra then a.mt else 0):Int) - 24*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (scanRowsSound (m:=l) (pay:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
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
end Cached8101.Cross.BlockBudget.Front21.P23D11X1X2X2L0
