import PEqualNP.Research.L_meta_8101.L_meta_8101_P27SevenTenT001D9X3X2X2Codes
namespace Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D9X3X2X2L3
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P27SevenTenT001D9X3X2X2Base
abbrev capW:Meter:=⟨2,9⟩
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
abbrev capZ:Meter:=⟨3,9⟩
def ZScore (a:Atom):Int:=(342:Int)*primaryTagFn a+(0)
theorem sumZ (L:Ledger):L.total ZScore=(342:Int)*L.total primaryTagFn+(0):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![3048,1098,0,0,1236],![1098,44,110,464,0,0,94,94,276,0,0,0,142,249,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![3048,1098,0,0,1236] : Fin 5→Int) a.role - 1098*(a.n:Int) - 44*(a.t:Int) - 110*((if a.pure then a.h else 0):Int) - 464*((if a.pure then a.v else 0):Int) - 94*((a.h*a.mt):Int) - 94*((a.h*a.mf):Int) + 276*((en a.n a.h):Int) + 142*((if a.extra then a.mt else 0):Int) + 249*((if a.extra then a.mf else 0):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.sound P27SevenTenT001D9X3X2X2Codes.rEq (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P27SevenTenT001D9X3X2X2L3
