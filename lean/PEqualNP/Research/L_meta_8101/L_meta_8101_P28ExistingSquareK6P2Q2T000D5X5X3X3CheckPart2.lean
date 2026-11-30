import PEqualNP.Research.L_meta_8101.L_meta_8101_P28ExistingSquareK6P2Q2T000D5X5X3X3Codes
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D5X5X3X3L6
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
def ZScore (a:Atom):Int:=(-214:Int)*probe0 a+((6:Int)*primaryFringeFn a+((202:Int)*primaryTagFn a+(0)))
theorem sumZ (L:Ledger):L.total ZScore=(-214:Int)*L.total probe0+((6:Int)*L.total primaryFringeFn+((202:Int)*L.total primaryTagFn+(0))):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![974,430,0,0,0],![430,46,27,0,0,0,27,18,40,0,0,0,27,18,0,128,54],0⟩
def priceZ (a:Atom):Int:=(![974,430,0,0,0] : Fin 5→Int) a.role - 430*(a.n:Int) - 46*(a.t:Int) - 27*((if a.pure then a.h else 0):Int) - 27*((a.h*a.mt):Int) - 18*((a.h*a.mf):Int) + 40*((en a.n a.h):Int) + 27*((if a.extra then a.mt else 0):Int) + 18*((if a.extra then a.mf else 0):Int) - 128*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 54*((tailCost a):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D5X5X3X3Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D5X5X3X3L6
namespace Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D5X5X3X3L7
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P28ExistingSquareK6P2Q2T000D5X5X3X3Base
abbrev capW:Meter:=⟨3,5⟩
def WScore (a:Atom):Int:=(503:Int)*tagFeeFn a+((156:Int)*primaryTagFn a+(0))
theorem sumW (L:Ledger):L.total WScore=(503:Int)*L.total tagFeeFn+((156:Int)*L.total primaryTagFn+(0)):=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![5448,806,0,0,0],![806,1131,0,65,730,157,182,13,273,0,0,0,338,13,0,0,26],0⟩
def priceW (a:Atom):Int:=(![5448,806,0,0,0] : Fin 5→Int) a.role - 806*(a.n:Int) - 1131*(a.t:Int) - 65*((if a.pure then a.v else 0):Int) - 730*((if a.pure then a.g else 0):Int) - 157*((if a.pure then a.b else 0):Int) - 182*((a.h*a.mt):Int) - 13*((a.h*a.mf):Int) + 273*((en a.n a.h):Int) + 338*((if a.extra then a.mt else 0):Int) + 13*((if a.extra then a.mf else 0):Int) + 26*((tailCost a):Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (Catalogue23.sound P28ExistingSquareK6P2Q2T000D5X5X3X3Codes.lEq (p:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨5,5⟩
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
end Cached8101.Cross.BlockBudget.Front21.P28ExistingSquareK6P2Q2T000D5X5X3X3L7
