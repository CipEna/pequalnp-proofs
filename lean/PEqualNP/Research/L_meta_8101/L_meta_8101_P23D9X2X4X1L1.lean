import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D9X2X4X1Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D9X2X4X1L1
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D9X2X4X1Base
abbrev capW:Meter:=⟨4,9⟩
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
abbrev capZ:Meter:=⟨2,9⟩
def ZScore (a:Atom):Int:=(160:Int)*primaryTagFn a+(0)
theorem sumZ (L:Ledger):L.total ZScore=(160:Int)*L.total primaryTagFn+(0):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![1248,630,0,0,612],![516,56,21,125,0,0,40,25,146,31,0,0,0,0,0,31,0],0⟩
def priceZ (a:Atom):Int:=(![1248,630,0,0,612] : Fin 5→Int) a.role - 516*(a.n:Int) - 56*(a.t:Int) - 21*((if a.pure then a.h else 0):Int) - 125*((if a.pure then a.v else 0):Int) - 40*((a.h*a.mt):Int) - 25*((a.h*a.mf):Int) + 146*((en a.n a.h):Int) + 31*((a.n*a.v):Int) - 31*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (scanRowsSound (m:=r) (pay:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D9X2X4X1L1
