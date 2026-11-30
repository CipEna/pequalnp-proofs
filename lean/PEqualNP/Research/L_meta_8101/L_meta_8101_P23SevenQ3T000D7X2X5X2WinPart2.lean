import PEqualNP.Research.L_meta_8101.L_meta_8101_P23SevenQ3T000D7X2X5X2WinData
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D7X2X5X2L6
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23SevenQ3T000D7X2X5X2Base
abbrev capW:Meter:=⟨5,7⟩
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
abbrev capZ:Meter:=⟨2,7⟩
def ZScore (a:Atom):Int:=(134:Int)*tagFeeFn a+((148:Int)*primaryTagFn a+(0))
theorem sumZ (L:Ledger):L.total ZScore=(134:Int)*L.total tagFeeFn+((148:Int)*L.total primaryTagFn+(0)):=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![1794,536,0,0,0],![536,324,0,60,152,0,53,15,184,0,18,0,53,15,0,58,4],0⟩
def priceZ (a:Atom):Int:=(![1794,536,0,0,0] : Fin 5→Int) a.role - 536*(a.n:Int) - 324*(a.t:Int) - 60*((if a.pure then a.v else 0):Int) - 152*((if a.pure then a.g else 0):Int) - 53*((a.h*a.mt):Int) - 15*((a.h*a.mf):Int) + 184*((en a.n a.h):Int) + 18*((ce a.t a.g):Int) + 53*((if a.extra then a.mt else 0):Int) + 15*((if a.extra then a.mf else 0):Int) - 58*((if a.extra then 0 else Fringe18.fringePay a.t a.g a.v):Int) + 4*((tailCost a):Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 0 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 0 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (Catalogue23.coveredSound P23SevenQ3T000D7X2X5X2WinData.rOk (p:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23SevenQ3T000D7X2X5X2L6
