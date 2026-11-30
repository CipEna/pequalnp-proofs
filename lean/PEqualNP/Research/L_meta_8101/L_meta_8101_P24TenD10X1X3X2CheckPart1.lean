import PEqualNP.Research.L_meta_8101.L_meta_8101_P24TenD10X1X3X2Codes
namespace Cached8101.Cross.BlockBudget.Front21.P24TenD10X1X3X2L3
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24TenD10X1X3X2Base
abbrev capW:Meter:=⟨3,10⟩
def WScore (a:Atom):Int:=(-14:Int)*probe0 a+((-6:Int)*probe1 a+((6:Int)*probe2 a+(0)))
theorem sumW (L:Ledger):L.total WScore=(-14:Int)*L.total probe0+((-6:Int)*L.total probe1+((6:Int)*L.total probe2+(0))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![66,26,0,0,0],![12,10,0,0,4,0,1,2,6,0,0,0,2,4,0,8,0],0⟩
def priceW (a:Atom):Int:=(![66,26,0,0,0] : Fin 5→Int) a.role - 12*(a.n:Int) - 10*(a.t:Int) - 4*((if a.pure then a.g else 0):Int) - 1*((a.h*a.mt):Int) - 2*((a.h*a.mf):Int) + 6*((en a.n a.h):Int) + 2*((if a.extra then a.mt else 0):Int) + 4*((if a.extra then a.mf else 0):Int) - 8*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P24TenD10X1X3X2Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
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
end Cached8101.Cross.BlockBudget.Front21.P24TenD10X1X3X2L3
namespace Cached8101.Cross.BlockBudget.Front21.P24TenD10X1X3X2L4
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24TenD10X1X3X2Base
abbrev capW:Meter:=⟨3,10⟩
def WScore (a:Atom):Int:=(-8:Int)*probe1 a+((-13:Int)*probe2 a+((1:Int)*tagSpillFn a+(0)))
theorem sumW (L:Ledger):L.total WScore=(-8:Int)*L.total probe1+((-13:Int)*L.total probe2+((1:Int)*L.total tagSpillFn+(0))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![16,14,0,0,0],![12,1,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![16,14,0,0,0] : Fin 5→Int) a.role - 12*(a.n:Int) - 1*(a.t:Int) + 4*((en a.n a.h):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P24TenD10X1X3X2Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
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
end Cached8101.Cross.BlockBudget.Front21.P24TenD10X1X3X2L4
