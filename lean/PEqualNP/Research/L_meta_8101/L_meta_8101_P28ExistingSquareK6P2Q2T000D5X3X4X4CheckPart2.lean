import PEqualNP.Research.L_meta_8101.L_meta_8101_P28ExistingSquareK6P2Q2T000D5X3X4X4Codes
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D5X3X4X4L6
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P28ExistingSquareK6P2Q2T000D5X3X4X4Base
abbrev capW:Meter:=⟨4,1⟩
def WScore (a:Atom):Int:=(45:Int)*probe0 a+((176:Int)*probe3 a+((90:Int)*primaryFringeFn a+((217:Int)*primaryTagFn a+(0))))
theorem sumW (L:Ledger):L.total WScore=(45:Int)*L.total probe0+((176:Int)*L.total probe3+((90:Int)*L.total primaryFringeFn+((217:Int)*L.total primaryTagFn+(0)))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![963,492,0,0,0],![492,45,0,0,0,0,44,29,73,0,0,0,44,29,0,119,44],0⟩
def priceW (a:Atom):Int:=(![963,492,0,0,0] : Fin 5→Int) a.role - 492*(a.n:Int) - 45*(a.t:Int) - 44*((a.h*a.mt):Int) - 29*((a.h*a.mf):Int) + 73*((en a.n a.h):Int) + 44*((if a.extra then a.mt else 0):Int) + 29*((if a.extra then a.mf else 0):Int) - 119*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 44*((tailCost a):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D5X3X4X4Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨3,5⟩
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
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D5X3X4X4L6
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D5X3X4X4L7
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P28ExistingSquareK6P2Q2T000D5X3X4X4Base
abbrev capW:Meter:=⟨4,1⟩
def WScore (a:Atom):Int:=(2:Int)*probe0 a+((-8:Int)*probe3 a+((24:Int)*probe4 a+((4:Int)*primaryTagFn a+(0))))
theorem sumW (L:Ledger):L.total WScore=(2:Int)*L.total probe0+((-8:Int)*L.total probe3+((24:Int)*L.total probe4+((4:Int)*L.total primaryTagFn+(0)))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![54,10,0,0,0],![10,2,0,8,0,0,2,2,3,0,0,0,2,2,0,0,3],0⟩
def priceW (a:Atom):Int:=(![54,10,0,0,0] : Fin 5→Int) a.role - 10*(a.n:Int) - 2*(a.t:Int) - 8*((if a.pure then a.v else 0):Int) - 2*((a.h*a.mt):Int) - 2*((a.h*a.mf):Int) + 3*((en a.n a.h):Int) + 2*((if a.extra then a.mt else 0):Int) + 2*((if a.extra then a.mf else 0):Int) + 3*((tailCost a):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D5X3X4X4Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨3,5⟩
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
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D5X3X4X4L7
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D5X3X4X4L8
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P28ExistingSquareK6P2Q2T000D5X3X4X4Base
abbrev capW:Meter:=⟨4,1⟩
def WScore (a:Atom):Int:=(38:Int)*probe0 a+((-34:Int)*probe4 a+((49:Int)*primaryTagFn a+(0)))
theorem sumW (L:Ledger):L.total WScore=(38:Int)*L.total probe0+((-34:Int)*L.total probe4+((49:Int)*L.total primaryTagFn+(0))):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![250,90,0,0,0],![90,38,0,18,0,0,8,4,7,0,0,0,8,4,0,0,12],0⟩
def priceW (a:Atom):Int:=(![250,90,0,0,0] : Fin 5→Int) a.role - 90*(a.n:Int) - 38*(a.t:Int) - 18*((if a.pure then a.v else 0):Int) - 8*((a.h*a.mt):Int) - 4*((a.h*a.mf):Int) + 7*((en a.n a.h):Int) + 8*((if a.extra then a.mt else 0):Int) + 4*((if a.extra then a.mf else 0):Int) + 12*((tailCost a):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D5X3X4X4Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨3,5⟩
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
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D5X3X4X4L8
