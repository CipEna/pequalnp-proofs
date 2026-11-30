import PEqualNP.Research.L_meta_8101.L_meta_8101_P24TenD9X1X4X2Codes
namespace Cached8101.Cross.BlockBudget.Front21.P24TenD9X1X4X2L3
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24TenD9X1X4X2Base
abbrev capW:Meter:=⟨4,9⟩
def WScore (a:Atom):Int:=(6:Int)*probe3 a+(0)
theorem sumW (L:Ledger):L.total WScore=(6:Int)*L.total probe3+(0):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![0,6,0,0,0],![4,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],0⟩
def priceW (a:Atom):Int:=(![0,6,0,0,0] : Fin 5→Int) a.role - 4*(a.n:Int) + 1*((en a.n a.h):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P24TenD9X1X4X2Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,9⟩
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
end Cached8101.Cross.BlockBudget.Front21.P24TenD9X1X4X2L3
namespace Cached8101.Cross.BlockBudget.Front21.P24TenD9X1X4X2L4
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24TenD9X1X4X2Base
abbrev capW:Meter:=⟨4,9⟩
def WScore (a:Atom):Int:=(-1:Int)*probe3 a+((8:Int)*probe5 a+(0))
theorem sumW (L:Ledger):L.total WScore=(-1:Int)*L.total probe3+((8:Int)*L.total probe5+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![20,4,0,0,0],![4,0,0,4,0,0,1,1,2,0,0,0,2,2,0,0,0],0⟩
def priceW (a:Atom):Int:=(![20,4,0,0,0] : Fin 5→Int) a.role - 4*(a.n:Int) - 4*((if a.pure then a.v else 0):Int) - 1*((a.h*a.mt):Int) - 1*((a.h*a.mf):Int) + 2*((en a.n a.h):Int) + 2*((if a.extra then a.mt else 0):Int) + 2*((if a.extra then a.mf else 0):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P24TenD9X1X4X2Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,9⟩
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
end Cached8101.Cross.BlockBudget.Front21.P24TenD9X1X4X2L4
namespace Cached8101.Cross.BlockBudget.Front21.P24TenD9X1X4X2L5
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P24TenD9X1X4X2Base
abbrev capW:Meter:=⟨4,9⟩
def WScore (a:Atom):Int:=(2090:Int)*probe0 a+((-2874:Int)*probe2 a+((-52508:Int)*probe5 a+((130:Int)*fringeDebit2 a+((640:Int)*fringeDebit3 a+(0)))))
theorem sumW (L:Ledger):L.total WScore=(2090:Int)*L.total probe0+((-2874:Int)*L.total probe2+((-52508:Int)*L.total probe5+((130:Int)*L.total fringeDebit2+((640:Int)*L.total fringeDebit3+(0))))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![90576,62928,0,0,0],![46216,2482,0,33858,0,0,1045,1750,13572,0,0,0,2090,3500,0,0,0],90⟩
def priceW (a:Atom):Int:=(![90576,62928,0,0,0] : Fin 5→Int) a.role - 46216*(a.n:Int) - 2482*(a.t:Int) - 33858*((if a.pure then a.v else 0):Int) - 1045*((a.h*a.mt):Int) - 1750*((a.h*a.mf):Int) + 13572*((en a.n a.h):Int) + 2090*((if a.extra then a.mt else 0):Int) + 3500*((if a.extra then a.mf else 0):Int) + 90*(a.owners:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P24TenD9X1X4X2Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨1,9⟩
def ZScore (a:Atom):Int:=(2130:Int)*probe1 a+((1000:Int)*probe4 a+((160:Int)*primaryFringeFn a+((-130:Int)*fringeRefund2 a+((-640:Int)*fringeRefund3 a+(0)))))
theorem sumZ (L:Ledger):L.total ZScore=(2130:Int)*L.total probe1+((1000:Int)*L.total probe4+((160:Int)*L.total primaryFringeFn+((-130:Int)*L.total fringeRefund2+((-640:Int)*L.total fringeRefund3+(0))))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![4680,640,0,0,0],![620,1480,0,0,0,0,0,20,300,0,0,0,0,40,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![4680,640,0,0,0] : Fin 5→Int) a.role - 620*(a.n:Int) - 1480*(a.t:Int) - 20*((a.h*a.mf):Int) + 300*((en a.n a.h):Int) + 40*((if a.extra then a.mf else 0):Int) - 90*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 90 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 90 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P24TenD9X1X4X2Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P24TenD9X1X4X2L5
