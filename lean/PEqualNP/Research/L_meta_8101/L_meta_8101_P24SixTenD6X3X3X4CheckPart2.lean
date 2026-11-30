import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SixTenD6X3X3X4Codes
namespace Cached8101.Cross.BlockBudget.Front21.P24SixTenD6X3X3X4L6
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24SixTenD6X3X3X4Base
abbrev capW:Meter:=⟨3,6⟩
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
abbrev capZ:Meter:=⟨3,6⟩
def ZScore (a:Atom):Int:=(-385:Int)*probe0 a+((15:Int)*primaryFringeFn a+((199:Int)*primaryTagFn a+((12:Int)*tagSpillFn a+(0))))
theorem sumZ (L:Ledger):L.total ZScore=(-385:Int)*L.total probe0+((15:Int)*L.total primaryFringeFn+((199:Int)*L.total primaryTagFn+((12:Int)*L.total tagSpillFn+(0)))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![1525,799,0,0,0],![799,12,0,0,0,0,68,35,276,0,0,0,101,35,0,123,0],0⟩
def priceZ (a:Atom):Int:=(![1525,799,0,0,0] : Fin 5→Int) a.role - 799*(a.n:Int) - 12*(a.t:Int) - 68*((a.h*a.mt):Int) - 35*((a.h*a.mf):Int) + 276*((en a.n a.h):Int) + 101*((if a.extra then a.mt else 0):Int) + 35*((if a.extra then a.mf else 0):Int) - 123*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P24SixTenD6X3X3X4Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P24SixTenD6X3X3X4L6
