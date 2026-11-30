import PEqualNP.Research.L_meta_8101.L_meta_8101_P23D9X2X5X0Base
namespace Cached8101.Cross.BlockBudget.Front21.P23D9X2X5X0L0
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open P23D9X2X5X0Base
abbrev capW:Meter:=⟨5,9⟩
def WScore (a:Atom):Int:=0
theorem sumW (L:Ledger):L.total WScore=0:=by
  unfold WScore
  simp only [sumProbe,zeroProbe]
def W:Weigh:=⟨![7650,1056,0,0,2448],![1428,0,252,1458,0,0,324,306,528,0,0,0,648,0,0,0,0],372⟩
def priceW (a:Atom):Int:=(![7650,1056,0,0,2448] : Fin 5→Int) a.role - 1428*(a.n:Int) - 252*((if a.pure then a.h else 0):Int) - 1458*((if a.pure then a.v else 0):Int) - 324*((a.h*a.mt):Int) - 306*((a.h*a.mf):Int) + 528*((en a.n a.h):Int) + 648*((if a.extra then a.mt else 0):Int) + 372*(a.owners:Int) + WScore a
theorem costW (a:Atom):W.visibleBill 0 l a+1*WScore a=priceW a:=by
  simp [Weigh.visibleBill,priceW,W,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passW:∀a,Local l a → 0<l.num a.role → Below capW a → 0≤W.visibleBill 0 l a+1*WScore a:=by
  intro a loc pos limits;rw [costW]
  exact (of_decide_eq_true (scanRowsSound (m:=l) (pay:=fun a=>decide (Below capW a → 0≤priceW a)) (by decide +kernel) a loc pos)) limits
abbrev capZ:Meter:=⟨2,1⟩
def ZScore (a:Atom):Int:=0
theorem sumZ (L:Ledger):L.total ZScore=0:=by
  unfold ZScore
  simp only [sumProbe,zeroProbe]
def Z:Weigh:=⟨![55707,15624,0,0,29388],![10106,8184,0,9207,1488,0,1302,1023,4898,0,0,1674,0,0,0,0,0],0⟩
def priceZ (a:Atom):Int:=(![55707,15624,0,0,29388] : Fin 5→Int) a.role - 10106*(a.n:Int) - 8184*(a.t:Int) - 9207*((if a.pure then a.v else 0):Int) - 1488*((if a.pure then a.g else 0):Int) - 1302*((a.h*a.mt):Int) - 1023*((a.h*a.mf):Int) + 4898*((en a.n a.h):Int) + 1674*((a.t*a.b):Int) - 372*(a.visibleRoom r:Int) + ZScore a
theorem costZ (a:Atom):Z.visibleBill 372 r a+1*ZScore a=priceZ a:=by
  simp [Weigh.visibleBill,priceZ,Z,Fin.sum_univ_succ,feat,negLaw,Atom.qty] <;> ring
theorem passZ:∀a,Local r a → 0<r.num a.role → Below capZ a → 0≤Z.visibleBill 372 r a+1*ZScore a:=by
  intro a loc pos limits;rw [costZ]
  exact (of_decide_eq_true (scanRowsSound (m:=r) (pay:=fun a=>decide (Below capZ a → 0≤priceZ a)) (by decide +kernel) a loc pos)) limits
end Cached8101.Cross.BlockBudget.Front21.P23D9X2X5X0L0
