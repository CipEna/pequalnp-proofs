import PEqualNP.Research.L_meta_8101.L_meta_8101_P28ExistingSquareK6P2Q2T000D5X5X3X3Codes
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D5X5X3X3L3
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P28ExistingSquareK6P2Q2T000D5X5X3X3Base
abbrev capW:Meter:=⟨3,5⟩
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
abbrev capZ:Meter:=⟨2,1⟩
def ZScore (a:Atom):Int:=(1:Int)*tagFeeFn a+(0)
theorem sumZ (L:Ledger):L.total ZScore=(1:Int)*L.total tagFeeFn+(0):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![10,0,0,0,0],![0,4,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![10,0,0,0,0] : Fin 5→Int) a.role - 4*(a.t:Int) - 2*((if a.pure then a.b else 0):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D5X5X3X3Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D5X5X3X3L3
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D5X5X3X3L4
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P28ExistingSquareK6P2Q2T000D5X5X3X3Base
abbrev capW:Meter:=⟨3,5⟩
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
abbrev capZ:Meter:=⟨5,1⟩
def ZScore (a:Atom):Int:=(2:Int)*probe1 a+((1:Int)*primaryTagFn a+(0))
theorem sumZ (L:Ledger):L.total ZScore=(2:Int)*L.total probe1+((1:Int)*L.total primaryTagFn+(0)):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![0,2,0,0,0],![2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![0,2,0,0,0] : Fin 5→Int) a.role - 2*(a.n:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D5X5X3X3Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D5X5X3X3L4
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D5X5X3X3L5
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P28ExistingSquareK6P2Q2T000D5X5X3X3Base
abbrev capW:Meter:=⟨3,5⟩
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
abbrev capZ:Meter:=⟨5,1⟩
def ZScore (a:Atom):Int:=(34:Int)*probe0 a+((-16:Int)*probe1 a+((1:Int)*primaryFringeFn a+((8:Int)*primaryTagFn a+(0))))
theorem sumZ (L:Ledger):L.total ZScore=(34:Int)*L.total probe0+((-16:Int)*L.total probe1+((1:Int)*L.total primaryFringeFn+((8:Int)*L.total primaryTagFn+(0)))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![100,20,0,0,0],![20,0,0,16,0,0,4,4,6,0,0,0,4,4,0,0,6],0⟩
def priceZ (a:Atom):Int:=(![100,20,0,0,0] : Fin 5→Int) a.role - 20*(a.n:Int) - 16*((if a.pure then a.v else 0):Int) - 4*((a.h*a.mt):Int) - 4*((a.h*a.mf):Int) + 6*((en a.n a.h):Int) + 4*((if a.extra then a.mt else 0):Int) + 4*((if a.extra then a.mf else 0):Int) + 6*((tailCost a):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D5X5X3X3Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D5X5X3X3L5
